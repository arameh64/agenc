// The agenC checker. It reads the program through Clang, walks every function
// written in the .agc file and asks Z3 to prove each rule it needs.
//
// The main principle: anything the checker does not understand is an error.
// It must never skip a construct silently.
#include "agenc.h"

#include <clang/AST/ASTContext.h>
#include <clang/AST/Attr.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Frontend/ASTUnit.h>
#include <clang/Lex/Lexer.h>
#include <clang/Tooling/Tooling.h>
#include <llvm/ADT/SmallString.h>
#include <z3++.h>

#include <functional>
#include <map>
#include <optional>
#include <set>

using namespace clang;

namespace {

struct Val {
  enum K { Void, Int, Bool, Vec, Struct } k = Void;
  std::vector<z3::expr> e;  // Int/Bool: {value}; Vec: {elements, size}
  std::vector<Val> f;       // Struct: one value per field, in order
};
struct State {
  std::map<const VarDecl*, Val> vars;
  std::vector<z3::expr> facts;
  bool dead = false;
};
struct Contract {
  const FunctionDecl* fn = nullptr;  // the generated marker function
  std::vector<const Expr*> req, ens;
  const VarDecl* result = nullptr;
  bool hasBody = false, declared = false;
};
struct Unsupported { SourceLocation loc; std::string what, hint; };

const Expr* strip(const Expr* e) { return e->IgnoreParens(); }

std::string markerName(const Stmt* s) {
  if (auto* ew = dyn_cast_or_null<ExprWithCleanups>(s)) s = ew->getSubExpr();
  auto* c = dyn_cast_or_null<CallExpr>(s);
  auto* f = c ? c->getDirectCallee() : nullptr;
  return f && f->getIdentifier() && f->getName().starts_with("__agenc_") ? f->getName().str() : "";
}
const Expr* markerArg(const Stmt* s) {
  if (auto* ew = dyn_cast<ExprWithCleanups>(s)) s = ew->getSubExpr();
  return cast<CallExpr>(s)->getArg(0);
}
bool isUnsafe(const Stmt* s) {
  auto* c = dyn_cast_or_null<CompoundStmt>(s);
  return c && !c->body_empty() && markerName(c->body_front()) == "__agenc_unsafe";
}

// Which variables a piece of code may change. Every mention counts as a change
// unless it is clearly a read. `elems` means only elements change, not the size.
struct Mods : RecursiveASTVisitor<Mods> {
  std::map<const VarDecl*, bool> whole;
  bool shouldVisitImplicitCode() const { return true; }
  static const VarDecl* base(const Expr* e) {
    auto* d = dyn_cast<DeclRefExpr>(strip(e));
    return d ? dyn_cast<VarDecl>(d->getDecl()) : nullptr;
  }
  static const CXXOperatorCallExpr* subscript(const Expr* e) {
    auto* o = dyn_cast<CXXOperatorCallExpr>(strip(e));
    return o && o->getOperator() == OO_Subscript && base(o->getArg(0)) ? o : nullptr;
  }
  // For `v`, `v.f`, `v[i]` and mixes of them: visits only the indexes.
  bool readPath(const Expr* e) {
    std::vector<const Expr*> idx;
    for (e = strip(e);;) {
      if (base(e)) break;
      if (auto* m = dyn_cast<MemberExpr>(e); m && !m->isArrow() && isa<FieldDecl>(m->getMemberDecl())) e = strip(m->getBase());
      else if (auto* o = dyn_cast<CXXOperatorCallExpr>(e); o && o->getOperator() == OO_Subscript) {
        idx.push_back(o->getArg(1));
        e = strip(o->getArg(0));
      } else if (auto* ic = dyn_cast<ImplicitCastExpr>(e); ic && ic->getCastKind() == CK_NoOp) e = strip(ic->getSubExpr());
      else return false;
    }
    for (auto* i : idx) TraverseStmt(const_cast<Expr*>(i));
    return true;
  }
  bool TraverseImplicitCastExpr(ImplicitCastExpr* c) {
    const Expr* s = strip(c->getSubExpr());
    if (c->getCastKind() == CK_LValueToRValue && readPath(s)) return true;
    if (c->getCastKind() == CK_NoOp && c->getType().isConstQualified() && readPath(s)) return true;
    return TraverseStmt(c->getSubExpr());
  }
  bool TraverseCXXOperatorCallExpr(CXXOperatorCallExpr* o) {
    if (subscript(o) && !o->getArg(0)->getType().isConstQualified()) {
      whole.insert({base(o->getArg(0)), false});
      return TraverseStmt(o->getArg(1));
    }
    return RecursiveASTVisitor::TraverseCXXOperatorCallExpr(o);
  }
  bool VisitDeclRefExpr(DeclRefExpr* d) {
    if (auto* v = dyn_cast<VarDecl>(d->getDecl()))
      if (!v->getType().getNonReferenceType().isConstQualified()) whole[v] = true;
    return true;
  }
};

struct Verifier {
  ASTContext& ctx;
  VerifyResult& out;
  z3::context z;
  std::map<const FunctionDecl*, Contract> contracts;
  std::set<std::string> reported;
  int fresh = 0;

  // Per function
  const FunctionDecl* fn = nullptr;
  std::map<const VarDecl*, Val> entry;
  State* oldState = nullptr;      // what old(...) reads, inside an ensure
  bool obligations = true;        // false: assume instead of proving
  bool inClause = false;
  bool effects = false;           // may this expression change variables?
  struct Loop { std::vector<State> brk, cont; };
  std::vector<Loop*> loops;

  Verifier(ASTContext& c, VerifyResult& o) : ctx(c), out(o) {}

  // ---- helpers ----
  int line(SourceLocation l) {
    return (int)ctx.getSourceManager().getPresumedLoc(ctx.getSourceManager().getExpansionLoc(l)).getLine();
  }
  std::string text(const Stmt* s) {
    // Clauses are wrapped in bool(...) when lowered; don't show that.
    if (auto* c = dyn_cast<CXXFunctionalCastExpr>(s); c && c->getType()->isBooleanType()) s = c->getSubExpr()->IgnoreImpCasts()->IgnoreParens();
    auto& sm = ctx.getSourceManager();
    auto r = CharSourceRange::getTokenRange(sm.getExpansionLoc(s->getBeginLoc()), sm.getExpansionLoc(s->getEndLoc()));
    std::string t = Lexer::getSourceText(r, sm, ctx.getLangOpts()).str(), o;
    for (char c : t) {
      if (isspace((unsigned char)c)) { if (!o.empty() && o.back() != ' ') o += ' '; }
      else o += c;
    }
    for (size_t p; (p = o.find("__agenc_")) != std::string::npos;) o.erase(p, 8);
    return o;
  }
  [[noreturn]] void no(SourceLocation l, const std::string& what, const std::string& hint = "") {
    throw Unsupported{l, what, hint.empty() ? "rewrite it with supported features, or move it into an `unsafe { }` block" : hint};
  }
  void report(Diag d) {
    std::string key = std::to_string(d.line) + d.code + d.message;
    if (reported.insert(key).second) out.diags.push_back(std::move(d));
  }
  z3::expr num(const std::string& s) { return z.int_val(s.c_str()); }
  z3::expr pow2(unsigned n) {
    llvm::APInt v(n + 1, 0);
    v.setBit(n);
    llvm::SmallString<64> s;
    v.toStringUnsigned(s);
    return num(s.c_str());
  }
  bool isInt(QualType t) {
    t = t.getNonReferenceType().getCanonicalType().getUnqualifiedType();
    auto* b = dyn_cast<BuiltinType>(t);
    return b && b->isInteger() && b->getKind() != BuiltinType::Bool && ctx.getIntWidth(t) <= 64 && !t.isVolatileQualified();
  }
  bool isBool(QualType t) { return t.getNonReferenceType()->isBooleanType() && !t.getNonReferenceType().isVolatileQualified(); }
  std::optional<QualType> vecElem(QualType t) {
    t = t.getNonReferenceType().getCanonicalType();
    auto* rd = t->getAsCXXRecordDecl();
    auto* sp = dyn_cast_or_null<ClassTemplateSpecializationDecl>(rd);
    if (!sp || !sp->isInStdNamespace() || sp->getName() != "vector" || t.isVolatileQualified()) return {};
    auto& a = sp->getTemplateArgs();
    if (a.size() != 2 || a[0].getKind() != TemplateArgument::Type || !isInt(a[0].getAsType())) return {};
    auto* al = a[1].getKind() == TemplateArgument::Type ? a[1].getAsType()->getAsCXXRecordDecl() : nullptr;
    if (!al || !al->isInStdNamespace() || al->getName() != "allocator") return {};
    return a[0].getAsType();
  }
  // A plain struct: public fields of supported types and nothing else.
  const CXXRecordDecl* plain(QualType t) {
    t = t.getNonReferenceType().getCanonicalType();
    if (t.isVolatileQualified()) return nullptr;
    auto* d = t->getAsCXXRecordDecl();
    return d && plainDecl(d) ? d->getDefinition() : nullptr;
  }
  bool plainDecl(const CXXRecordDecl* d) {
    d = d->getDefinition();
    auto& sm = ctx.getSourceManager();
    if (!d || !sm.isWrittenInMainFile(sm.getExpansionLoc(d->getLocation()))) return false;
    if (d->isUnion() || d->isInvalidDecl() || d->getNumBases() || !d->isAggregate() || isa<ClassTemplateSpecializationDecl>(d) || d->getDescribedClassTemplate()) return false;
    for (auto* m : d->decls()) {
      if (m->isImplicit() || isa<EmptyDecl>(m)) continue;
      auto* f = dyn_cast<FieldDecl>(m);
      if (!f || f->isBitField() || f->isMutable() || f->getType()->isReferenceType() || f->getType().isConstQualified() || !supported(f->getType())) return false;
    }
    return true;
  }
  bool supported(QualType t) { return isInt(t) || isBool(t) || vecElem(t) || plain(t); }
  z3::expr lo(QualType t) {
    return t->isSignedIntegerType() ? -pow2(ctx.getIntWidth(t) - 1) : z.int_val(0);
  }
  z3::expr hi(QualType t) {  // exclusive
    return pow2(ctx.getIntWidth(t) - (t->isSignedIntegerType() ? 1 : 0));
  }
  z3::expr inRange(z3::expr e, QualType t) {
    t = t.getNonReferenceType().getCanonicalType().getUnqualifiedType();
    return e >= lo(t) && e < hi(t);
  }
  z3::expr wrap(z3::expr e, QualType t) {
    z3::expr m = pow2(ctx.getIntWidth(t)), l = lo(t);
    return z3::ite(inRange(e, t), e, z3::mod(e - l, m) + l);
  }
  std::string nm(const std::string& s) { return s + "!" + std::to_string(fresh++); }
  Val havoc(QualType t, State& st, const std::string& name) {
    if (isBool(t)) return {Val::Bool, {z.bool_const(nm(name).c_str())}};
    if (isInt(t)) {
      auto e = z.int_const(nm(name).c_str());
      st.facts.push_back(inRange(e, t));
      return {Val::Int, {e}};
    }
    if (vecElem(t)) {
      auto a = z.constant(nm(name).c_str(), z.array_sort(z.int_sort(), z.int_sort()));
      auto n = z.int_const(nm(name + ".size").c_str());
      st.facts.push_back(n >= 0 && n < pow2(61));
      return {Val::Vec, {a, n}};
    }
    if (auto* d = plain(t)) {
      Val v{Val::Struct, {}, {}};
      for (auto* f : d->fields()) v.f.push_back(havoc(f->getType(), st, name + "." + f->getNameAsString()));
      return v;
    }
    return {};
  }

  // ---- proving ----
  bool holds(const State& st, const z3::expr& goal, std::string* ce = nullptr) {
    z3::solver s(z);
    z3::params p(z);
    p.set("timeout", 5000u);
    s.set(p);
    for (auto& f : st.facts) s.add(f);
    s.add(!goal);
    auto r = s.check();
    if (r == z3::unsat) return true;
    if (r == z3::sat && ce) {
      auto m = s.get_model();
      std::map<std::string, std::string> vals;
      std::function<void(const std::string&, QualType, const Val&)> show = [&](const std::string& n, QualType t, const Val& x) {
        if (x.k == Val::Struct) {
          size_t i = 0;
          for (auto* f : plain(t)->fields()) show(n + "." + f->getNameAsString(), f->getType(), x.f[i++]);
        }
        if (x.k == Val::Int || x.k == Val::Bool) vals[n] = m.eval(x.e[0], true).to_string();
        if (x.k == Val::Vec) vals[n + ".size()"] = m.eval(x.e[1], true).to_string();
      };
      for (auto& [v, x] : st.vars) if (v->getIdentifier()) show(v->getNameAsString(), v->getType(), x);
      for (auto& [n, x] : vals) {
        std::string t = x;
        if (t.rfind("(- ", 0) == 0) t = "-" + t.substr(3, t.size() - 4);
        *ce += (ce->empty() ? "" : ", ") + n + " = " + t;
      }
    } else if (ce)
      *ce = "";
    return false;
  }
  void need(State& st, const z3::expr& goal, SourceLocation l, const char* code, const std::string& msg, const std::string& hint) {
    if (st.dead) return;
    if (obligations) {
      std::string ce;
      if (holds(st, goal, &ce)) ++out.proved;
      else report({line(l), code, msg, hint, ce});
    }
    st.facts.push_back(goal);
  }

  // Runs f with an extra assumption; facts learned inside stay conditional.
  template <class F> auto under(State& st, z3::expr c, F f) {
    size_t n = st.facts.size();
    st.facts.push_back(c);
    auto v = f();
    std::vector<z3::expr> learned(st.facts.begin() + n + 1, st.facts.end());
    st.facts.erase(st.facts.begin() + n, st.facts.end());
    for (auto& x : learned) st.facts.push_back(z3::implies(c, x));
    return v;
  }

  // ---- expressions ----
  Val ev(const Expr* e, State& st) {
    bool fx = effects;
    effects = false;
    struct Restore { bool& r; bool v; ~Restore() { r = v; } } restore{effects, fx};
    SourceLocation at = e->getExprLoc();
    auto pass = [&](const Expr* s) { effects = fx; return ev(s, st); };

    if (auto* x = dyn_cast<ParenExpr>(e)) return pass(x->getSubExpr());
    if (auto* x = dyn_cast<ExprWithCleanups>(e)) return pass(x->getSubExpr());
    if (auto* x = dyn_cast<MaterializeTemporaryExpr>(e)) return pass(x->getSubExpr());
    if (auto* x = dyn_cast<CXXBindTemporaryExpr>(e)) return pass(x->getSubExpr());
    if (auto* x = dyn_cast<ConstantExpr>(e)) return pass(x->getSubExpr());
    if (auto* x = dyn_cast<SubstNonTypeTemplateParmExpr>(e)) return pass(x->getReplacement());
    if (auto* x = dyn_cast<CXXDefaultInitExpr>(e)) return ev(x->getExpr(), st);
    if (auto* x = dyn_cast<ImplicitValueInitExpr>(e)) return zero(x->getType(), at);
    if (auto* x = dyn_cast<InitListExpr>(e)) return initList(x, st);
    if (auto* x = dyn_cast<MemberExpr>(e)) return fieldOf(x, ev(x->getBase(), st));
    if (auto* x = dyn_cast<CXXDefaultArgExpr>(e)) no(x->getUsedLocation(), "default arguments");
    if (auto* x = dyn_cast<IntegerLiteral>(e)) {
      llvm::SmallString<32> s;
      x->getValue().toString(s, 10, x->getType()->isSignedIntegerType());
      if (!isInt(x->getType())) no(at, "this integer type");
      return {Val::Int, {num(s.c_str())}};
    }
    if (auto* x = dyn_cast<CharacterLiteral>(e)) {
      Expr::EvalResult r;
      if (isInt(x->getType()) && x->EvaluateAsInt(r, ctx)) return constant(r.Val.getInt());
    }
    if (auto* x = dyn_cast<CXXBoolLiteralExpr>(e)) return {Val::Bool, {z.bool_val(x->getValue())}};
    if (auto* x = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) {
      Expr::EvalResult r;
      if (x->getKind() == UETT_SizeOf && x->EvaluateAsInt(r, ctx)) return constant(r.Val.getInt());
    }
    if (auto* x = dyn_cast<DeclRefExpr>(e)) return ref(x, st);
    if (auto* x = dyn_cast<CastExpr>(e)) return cast_(x, st, fx);
    if (auto* x = dyn_cast<UnaryOperator>(e)) return unary(x, st, fx);
    if (auto* x = dyn_cast<BinaryOperator>(e)) return binary(x, st, fx);
    if (auto* x = dyn_cast<ConditionalOperator>(e)) {
      auto c = ev(x->getCond(), st).e[0];
      Val a = under(st, c, [&] { return ev(x->getTrueExpr(), st); });
      Val b = under(st, !c, [&] { return ev(x->getFalseExpr(), st); });
      if (a.k != b.k || a.k == Val::Void) no(at, "this `?:`");
      return pick(c, a, b);
    }
    if (auto* x = dyn_cast<CXXConstructExpr>(e)) return construct(x, st, fx);
    if (auto* x = dyn_cast<CXXOperatorCallExpr>(e)) return opcall(x, st, fx);
    if (auto* x = dyn_cast<CXXMemberCallExpr>(e)) return member(x, st, fx);
    if (auto* x = dyn_cast<CallExpr>(e)) return call(x, st, fx);
    no(at, "`" + text(e) + "`");
  }
  Val pick(const z3::expr& c, Val a, const Val& b) {
    for (size_t i = 0; i < a.e.size(); ++i) if (!z3::eq(a.e[i], b.e[i])) a.e[i] = z3::ite(c, a.e[i], b.e[i]);
    for (size_t i = 0; i < a.f.size(); ++i) a.f[i] = pick(c, a.f[i], b.f[i]);
    return a;
  }
  Val zero(QualType t, SourceLocation at) {
    if (isInt(t)) return {Val::Int, {z.int_val(0)}};
    if (isBool(t)) return {Val::Bool, {z.bool_val(false)}};
    if (vecElem(t)) return {Val::Vec, {z3::const_array(z.int_sort(), z.int_val(0)), z.int_val(0)}};
    no(at, "this empty initializer", "write out every value");
  }
  Val initList(const InitListExpr* x, State& st) {
    if (auto* d = plain(x->getType())) {
      Val v{Val::Struct, {}, {}};
      for (auto* i : x->inits()) v.f.push_back(ev(i, st));
      if (v.f.size() != (size_t)std::distance(d->field_begin(), d->field_end())) no(x->getBeginLoc(), "this initializer", "write out every value");
      return v;
    }
    if (x->getNumInits() == 1 && (isInt(x->getType()) || isBool(x->getType()))) return ev(x->getInit(0), st);
    if (x->getNumInits() == 0) return zero(x->getType(), x->getBeginLoc());
    no(x->getBeginLoc(), "this initializer");
  }
  size_t fieldIndex(const MemberExpr* m) {
    auto* f = dyn_cast<FieldDecl>(m->getMemberDecl());
    if (!f || m->isArrow() || !plain(m->getBase()->getType())) no(m->getExprLoc(), "`" + text(m) + "`");
    return f->getFieldIndex();
  }
  Val fieldOf(const MemberExpr* m, const Val& b) {
    size_t i = fieldIndex(m);
    if (b.k != Val::Struct || i >= b.f.size()) no(m->getExprLoc(), "`" + text(m) + "`");
    return b.f[i];
  }
  Val constant(const llvm::APSInt& v) {
    llvm::SmallString<32> s;
    v.toString(s, 10);
    return {Val::Int, {num(s.c_str())}};
  }
  Val ref(const DeclRefExpr* x, State& st) {
    auto* v = dyn_cast<VarDecl>(x->getDecl());
    if (!v) no(x->getExprLoc(), "`" + text(x) + "`");
    auto it = st.vars.find(v);
    if (it != st.vars.end()) return it->second;
    if (v->getType().isConstQualified() && isInt(v->getType()) && v->getAnyInitializer() && v->hasConstantInitialization())
      if (auto* a = v->evaluateValue(); a && a->isInt()) return constant(a->getInt());
    no(x->getExprLoc(), "using `" + text(x) + "` here", "safe code can only use integers, bools, std::vector of integers and plain structs; globals must be constants");
  }
  Val cast_(const CastExpr* x, State& st, bool fx) {
    if (isa<CXXReinterpretCastExpr>(x) || isa<CXXConstCastExpr>(x)) no(x->getExprLoc(), "this cast");
    auto sub = [&] { effects = fx; return ev(x->getSubExpr(), st); };
    QualType to = x->getType();
    switch (x->getCastKind()) {
      case CK_LValueToRValue: case CK_NoOp: case CK_ConstructorConversion: {
        Val v = sub();
        if (v.k == Val::Void) no(x->getExprLoc(), "this value");
        return v;
      }
      case CK_IntegralCast: {
        Val v = sub();
        if (!isInt(to)) no(x->getExprLoc(), "this integer type");
        if (v.k == Val::Bool) return {Val::Int, {z3::ite(v.e[0], z.int_val(1), z.int_val(0))}};
        if (v.k != Val::Int) no(x->getExprLoc(), "this cast");
        return {Val::Int, {wrap(v.e[0], to)}};
      }
      case CK_IntegralToBoolean: {
        Val v = sub();
        if (v.k == Val::Bool) return v;
        return {Val::Bool, {v.e[0] != 0}};
      }
      case CK_ToVoid: sub(); return {};
      default: no(x->getExprLoc(), "`" + text(x) + "`");
    }
  }
  // Writes val to a variable, a field or a vector element.
  void store(const Expr* l, Val val, State& st) {
    l = strip(l);
    if (auto* v = Mods::base(l)) {
      auto it = st.vars.find(v);
      if (it != st.vars.end() && it->second.k == val.k) { it->second = val; return; }
    } else if (auto* m = dyn_cast<MemberExpr>(l)) {
      Val b = ev(m->getBase(), st);
      Val old = fieldOf(m, b);
      if (old.k == val.k) { b.f[fieldIndex(m)] = val; store(m->getBase(), b, st); return; }
    } else if (auto* o = dyn_cast<CXXOperatorCallExpr>(l); o && o->getOperator() == OO_Subscript) {
      Val b = ev(o->getArg(0), st);
      if (b.k == Val::Vec && val.k == Val::Int) {
        auto i = index(o, st);
        b.e[0] = z3::store(b.e[0], i, val.e[0]);
        store(o->getArg(0), b, st);
        return;
      }
    }
    no(l->getExprLoc(), "assigning to `" + text(l) + "`");
  }
  z3::expr index(const CXXOperatorCallExpr* o, State& st) {
    Val v = ev(o->getArg(0), st), i = ev(o->getArg(1), st);
    if (v.k != Val::Vec || i.k != Val::Int) no(o->getExprLoc(), "`" + text(o) + "`");
    need(st, i.e[0] >= 0 && i.e[0] < v.e[1], o->getExprLoc(), "AG201",
         "can't prove that `" + text(o->getArg(1)) + "` is inside `" + text(o->getArg(0)) + "`",
         "check the index first, or add `require(" + text(o->getArg(1)) + " < " + text(o->getArg(0)) + ".size())`, or a loop `invariant`");
    return i.e[0];
  }
  void overflow(State& st, const z3::expr& r, QualType t, const Expr* x) {
    need(st, inRange(r, t), x->getExprLoc(), "AG202", "can't prove that `" + text(x) + "` doesn't overflow",
         "limit the inputs with `require(...)`, or use a wider type");
  }
  Val arith(BinaryOperatorKind op, z3::expr a, z3::expr b, QualType t, const Expr* x, State& st) {
    bool sg = t->isSignedIntegerType();
    auto fin = [&](z3::expr r) -> Val {
      if (sg) { overflow(st, r, t, x); return {Val::Int, {r}}; }
      return {Val::Int, {wrap(r, t)}};
    };
    switch (op) {
      case BO_Add: return fin(a + b);
      case BO_Sub: return fin(a - b);
      case BO_Mul: return fin(a * b);
      case BO_Div: case BO_Rem: {
        need(st, b != 0, x->getExprLoc(), "AG203", "can't prove that `" + text(x) + "` doesn't divide by zero",
             "check the divisor first, or add a `require(...)`");
        auto q = z3::ite(a >= 0, z3::ite(b > 0, a / b, -(a / -b)), z3::ite(b > 0, -((-a) / b), (-a) / (-b)));
        if (sg) overflow(st, q, t, x);
        return {Val::Int, {op == BO_Div ? q : a - b * q}};
      }
      default: no(x->getExprLoc(), "the operator in `" + text(x) + "`");
    }
  }
  Val unary(const UnaryOperator* x, State& st, bool fx) {
    if (x->isIncrementDecrementOp()) {
      if (!fx) no(x->getExprLoc(), "`" + text(x) + "` inside a larger expression", "put it in its own statement");
      QualType t = x->getType();
      if (!isInt(t)) no(x->getExprLoc(), "`" + text(x) + "`");
      auto r = ev(x->getSubExpr(), st).e[0] + (x->isIncrementOp() ? 1 : -1);
      if (t->isSignedIntegerType() || ctx.getIntWidth(t) < 32) {
        // Small types are promoted to int and converted back, which wraps.
        if (ctx.getIntWidth(t) < 32) r = wrap(r, t); else overflow(st, r, t, x);
      } else r = wrap(r, t);
      store(x->getSubExpr(), {Val::Int, {r}}, st);
      return {};
    }
    Val v = ev(x->getSubExpr(), st);
    switch (x->getOpcode()) {
      case UO_LNot: if (v.k == Val::Bool) return {Val::Bool, {!v.e[0]}}; break;
      case UO_Plus: if (v.k == Val::Int) return v; break;
      case UO_Minus:
        if (v.k != Val::Int) break;
        if (x->getType()->isSignedIntegerType()) { overflow(st, -v.e[0], x->getType(), x); return {Val::Int, {-v.e[0]}}; }
        return {Val::Int, {wrap(-v.e[0], x->getType())}};
      default: break;
    }
    no(x->getExprLoc(), "`" + text(x) + "`");
  }
  Val binary(const BinaryOperator* x, State& st, bool fx) {
    auto op = x->getOpcode();
    if (x->isAssignmentOp()) {
      if (!fx) no(x->getExprLoc(), "`" + text(x) + "` inside a larger expression", "put the assignment in its own statement");
      effects = true;  // the right side may be a call that changes variables
      Val r = ev(x->getRHS(), st);
      effects = false;
      if (auto* c = dyn_cast<CompoundAssignOperator>(x)) {
        QualType ct = c->getComputationResultType(), lt = x->getLHS()->getType();
        Val l = ev(x->getLHS(), st);
        if (!isInt(ct) || !isInt(lt) || l.k != Val::Int || r.k != Val::Int) no(x->getExprLoc(), "`" + text(x) + "`");
        auto a = wrap(l.e[0], c->getComputationLHSType());
        r = arith(BinaryOperator::getOpForCompoundAssignment(op), a, r.e[0], ct, x, st);
        r.e[0] = wrap(r.e[0], lt);
      }
      if (r.k == Val::Void) no(x->getExprLoc(), "`" + text(x) + "`");
      store(x->getLHS(), r, st);
      return {};
    }
    if (op == BO_LAnd || op == BO_LOr) {
      auto a = ev(x->getLHS(), st).e[0];
      auto b = under(st, op == BO_LAnd ? a : !a, [&] { return ev(x->getRHS(), st).e[0]; });
      return {Val::Bool, {op == BO_LAnd ? a && b : a || b}};
    }
    if (op == BO_Comma) no(x->getExprLoc(), "the comma operator");
    Val a = ev(x->getLHS(), st), b = ev(x->getRHS(), st);
    if (a.k == Val::Bool && b.k == Val::Bool && (op == BO_EQ || op == BO_NE))
      return {Val::Bool, {op == BO_EQ ? a.e[0] == b.e[0] : a.e[0] != b.e[0]}};
    if (a.k != Val::Int || b.k != Val::Int) no(x->getExprLoc(), "`" + text(x) + "`");
    auto &p = a.e[0], &q = b.e[0];
    switch (op) {
      case BO_LT: return {Val::Bool, {p < q}};
      case BO_GT: return {Val::Bool, {p > q}};
      case BO_LE: return {Val::Bool, {p <= q}};
      case BO_GE: return {Val::Bool, {p >= q}};
      case BO_EQ: return {Val::Bool, {p == q}};
      case BO_NE: return {Val::Bool, {p != q}};
      default: return arith(op, p, q, x->getType(), x, st);
    }
  }
  Val construct(const CXXConstructExpr* x, State& st, bool fx) {
    auto el = vecElem(x->getType());
    auto* c = x->getConstructor();
    if (!el && plain(x->getType()) && c->isCopyOrMoveConstructor()) {
      effects = fx;
      return ev(x->getArg(0), st);
    }
    if (!el) no(x->getExprLoc(), "the type `" + x->getType().getAsString(ctx.getPrintingPolicy()) + "`");
    if (c->isCopyOrMoveConstructor() && x->getNumArgs() >= 1) {
      effects = fx;
      return ev(x->getArg(0), st);
    }
    std::vector<const Expr*> a;
    for (auto* g : x->arguments()) if (!isa<CXXDefaultArgExpr>(g)) a.push_back(g);
    auto zero = z3::const_array(z.int_sort(), z.int_val(0));
    if (c->isTemplateInstantiation() && c->getPrimaryTemplate()) no(x->getExprLoc(), "building a vector from iterators");
    if (a.empty()) return {Val::Vec, {zero, z.int_val(0)}};
    const Expr* f = a[0];
    while (auto* ic = dyn_cast<ImplicitCastExpr>(f)) f = ic->getSubExpr();
    if (auto* il = dyn_cast<CXXStdInitializerListExpr>(f->IgnoreParens())) {
      const Expr* in = il->getSubExpr();
      if (auto* m = dyn_cast<MaterializeTemporaryExpr>(in)) in = m->getSubExpr();
      auto* l = dyn_cast<InitListExpr>(in->IgnoreParens());
      if (!l || a.size() != 1) no(x->getExprLoc(), "this vector initializer");
      z3::expr arr = zero;
      for (unsigned i = 0; i < l->getNumInits(); ++i) arr = z3::store(arr, z.int_val(i), ev(l->getInit(i), st).e[0]);
      return {Val::Vec, {arr, z.int_val(l->getNumInits())}};
    }
    if (!isInt(c->getParamDecl(0)->getType()) || a.size() > 2) no(x->getExprLoc(), "this vector constructor");
    Val n = ev(a[0], st);
    z3::expr arr = zero;
    if (a.size() == 2) {
      if (!isInt(c->getParamDecl(1)->getType())) no(x->getExprLoc(), "this vector constructor");
      arr = z3::const_array(z.int_sort(), ev(a[1], st).e[0]);
    }
    st.facts.push_back(n.e[0] < pow2(61));  // larger sizes throw
    return {Val::Vec, {arr, n.e[0]}};
  }
  Val opcall(const CXXOperatorCallExpr* x, State& st, bool fx) {
    if (x->getOperator() == OO_Subscript && vecElem(x->getArg(0)->getType())) {
      Val v = ev(x->getArg(0), st);
      auto i = index(x, st);
      auto r = z3::select(v.e[0], i);
      st.facts.push_back(inRange(r, *vecElem(x->getArg(0)->getType())));
      return {Val::Int, {r}};
    }
    if (prints(x, st)) {
      if (!fx || inClause) no(x->getExprLoc(), "printing inside a larger expression", "print in its own statement");
      return {};
    }
    if (x->getOperator() == OO_Equal && ((vecElem(x->getArg(0)->getType()) && vecElem(x->getArg(1)->getType())) ||
        (plain(x->getArg(0)->getType()) && ctx.hasSameUnqualifiedType(x->getArg(0)->getType(), x->getArg(1)->getType())))) {
      if (!fx) no(x->getExprLoc(), "`" + text(x) + "` inside a larger expression", "put the assignment in its own statement");
      effects = true;
      Val v = ev(x->getArg(1), st);
      effects = false;
      store(x->getArg(0), v, st);
      return {};
    }
    no(x->getExprLoc(), "`" + text(x) + "`");
  }
  // `std::cout << ...` with text, integers and bools. The library is trusted.
  bool prints(const Expr* e, State& st) {
    auto* x = dyn_cast<CXXOperatorCallExpr>(strip(e));
    if (!x) {
      auto* v = Mods::base(e);
      return v && v->isInStdNamespace() && (v->getName() == "cout" || v->getName() == "cerr");
    }
    auto* f = x->getDirectCallee();
    if (x->getOperator() != OO_LessLess || !f || !f->isInStdNamespace()) {
      auto* m = dyn_cast_or_null<CXXMethodDecl>(f);
      if (x->getOperator() != OO_LessLess || !m || !m->getParent()->isInStdNamespace()) return false;
    }
    if (!prints(x->getArg(0), st)) return false;
    const Expr* a = x->getArg(1)->IgnoreParenImpCasts();
    if (isa<StringLiteral>(a)) return true;
    if (auto* d = dyn_cast<DeclRefExpr>(a)) if (auto* g = dyn_cast<FunctionDecl>(d->getDecl()))
      return g->isInStdNamespace() && g->getIdentifier() && g->getName() == "endl";
    if (!isInt(x->getArg(1)->getType()) && !isBool(x->getArg(1)->getType())) no(a->getExprLoc(), "printing `" + text(a) + "`");
    ev(x->getArg(1), st);
    return true;
  }
  Val member(const CXXMemberCallExpr* x, State& st, bool fx) {
    const Expr* o = x->getImplicitObjectArgument();
    if (!o || !vecElem(o->getType()) || !x->getMethodDecl()->getIdentifier()) no(x->getExprLoc(), "calling `" + text(x) + "`");
    std::string n = x->getMethodDecl()->getName().str();
    Val v = ev(o, st);
    if (n == "size") return {Val::Int, {v.e[1]}};
    if (n == "empty") return {Val::Bool, {v.e[1] == 0}};
    auto nonempty = [&] {
      need(st, v.e[1] > 0, x->getExprLoc(), "AG204", "can't prove that `" + text(o) + "` isn't empty in `" + text(x) + "`",
           "check `!" + text(o) + ".empty()` first");
    };
    if (n == "front" || n == "back") {
      nonempty();
      auto r = z3::select(v.e[0], n == "front" ? z.int_val(0) : v.e[1] - 1);
      st.facts.push_back(inRange(r, *vecElem(o->getType())));
      return {Val::Int, {r}};
    }
    if (n == "push_back" || n == "pop_back" || n == "clear") {
      if (!fx || inClause) no(x->getExprLoc(), "`" + text(x) + "` inside a larger expression", "put it in its own statement");
      if (n == "push_back") {
        Val a = ev(x->getArg(0), st);
        v.e[0] = z3::store(v.e[0], v.e[1], a.e[0]);
        v.e[1] = v.e[1] + 1;
        st.facts.push_back(v.e[1] < pow2(61));  // a larger vector throws
      } else if (n == "pop_back") {
        nonempty();
        v.e[1] = v.e[1] - 1;
      } else
        v.e[1] = z.int_val(0);
      store(o, v, st);
      return {};
    }
    no(x->getExprLoc(), "`std::vector::" + n + "`");
  }
  State bind(const Contract& c, const std::vector<Val>& args, const State& from) {
    State s;
    s.facts = from.facts;
    for (unsigned i = 0; i < args.size(); ++i)
      if (args[i].k != Val::Void) s.vars[c.fn->getParamDecl(i)] = args[i];
    return s;
  }
  // Value of a clause. Its own safety was checked once, in checkContract.
  z3::expr clause(const Expr* e, State& s, State* old = nullptr) {
    bool o = obligations, ic = inClause;
    State* os = oldState;
    obligations = false; inClause = true; oldState = old;
    size_t n = s.facts.size();
    Val v = ev(e, s);
    // Only keep facts about types, which are always true. Side conditions of
    // the clause were proved in checkContract from the same assumptions.
    (void)n;
    obligations = o; inClause = ic; oldState = os;
    return v.e[0];
  }
  Val call(const CallExpr* x, State& st, bool fx) {
    auto* f = x->getDirectCallee();
    std::string m = markerName(x);
    if (m == "__agenc_old") {
      if (!oldState) no(x->getExprLoc(), "`old(...)` outside an `ensure`");
      State s = *oldState;
      size_t n = s.facts.size();
      Val v = ev(x->getArg(0), s);
      st.facts.insert(st.facts.end(), s.facts.begin() + n, s.facts.end());
      return v;
    }
    if (!m.empty()) no(x->getExprLoc(), m == "__agenc_invariant" ? "an `invariant` that isn't on a loop" : "`" + text(x) + "` here");
    if (!f) no(x->getExprLoc(), "calling through a pointer");
    if (inClause) no(x->getExprLoc(), "calling `" + text(x->getCallee()) + "` in a clause", "write the condition out");
    auto it = contracts.find(f->getCanonicalDecl());
    if (it == contracts.end() || !it->second.declared)
      no(x->getExprLoc(), "calling `" + text(x->getCallee()) + "`, which has no clauses agenC can see,",
         "declare it in this file with `require`/`ensure` clauses, or call it inside `unsafe { }`");
    Contract& c = it->second;
    if (!c.hasBody && !c.fn)
      no(x->getExprLoc(), "calling `" + f->getNameAsString() + "`, which has no body and no clauses,", "add clauses to its declaration, even just `require(true)`");
    // Exclusive access: a variable passed for changing may not be passed again.
    std::vector<Val> args;
    std::map<const VarDecl*, int> refs;
    std::vector<std::pair<unsigned, const VarDecl*>> muts;
    for (unsigned i = 0; i < x->getNumArgs(); ++i) {
      if (i >= f->getNumParams()) no(x->getExprLoc(), "variadic calls");
      QualType pt = f->getParamDecl(i)->getType();
      if (!supported(pt) || pt->isRValueReferenceType()) no(x->getArg(i)->getExprLoc(), "this argument type");
      args.push_back(ev(x->getArg(i), st));
      if (args.back().k == Val::Void) no(x->getArg(i)->getExprLoc(), "this argument");
      if (!pt->isReferenceType()) continue;
      struct Names : RecursiveASTVisitor<Names> {
        std::set<const VarDecl*> v;
        bool VisitDeclRefExpr(DeclRefExpr* d) { if (auto* y = dyn_cast<VarDecl>(d->getDecl())) v.insert(y); return true; }
      } names;
      names.TraverseStmt(const_cast<Expr*>(x->getArg(i)));
      for (auto* v : names.v) ++refs[v];
      if (!pt->getPointeeType().isConstQualified()) {
        auto* v = Mods::base(x->getArg(i));
        if (!v) no(x->getArg(i)->getExprLoc(), "passing `" + text(x->getArg(i)) + "` to be changed", "copy it into a variable, pass that, then copy it back");
        muts.push_back({i, v});
      }
    }
    if (!muts.empty() && !fx) no(x->getExprLoc(), "`" + text(x) + "` changes variables inside a larger expression", "store its result in a variable first");
    for (auto& [i, v] : muts)
      if (refs[v] > 1)
        report({line(x->getExprLoc()), "AG205", "`" + v->getNameAsString() + "` is passed to be changed and also passed another way in `" + text(x) + "`",
                "pass a copy for one of them", ""});
    State pre = c.fn ? bind(c, args, st) : State{};
    if (c.fn)
      for (auto* r : c.req) {
        auto g = clause(r, pre);
        size_t n = st.facts.size();
        st.facts = pre.facts;
        (void)n;
        need(st, g, x->getExprLoc(), "AG206", "can't prove `require(" + text(r) + ")` for the call `" + text(x) + "`",
             "check this before the call, or add it as a `require` on `" + fn->getNameAsString() + "`");
        pre.facts = st.facts;
      }
    std::vector<Val> after = args;
    for (auto& [i, v] : muts) after[i] = st.vars[v] = havoc(f->getParamDecl(i)->getType(), st, v->getNameAsString());
    Val res;
    if (!f->getReturnType()->isVoidType()) {
      if (!supported(f->getReturnType()) || f->getReturnType()->isReferenceType()) no(x->getExprLoc(), "this return type");
      res = havoc(f->getReturnType(), st, "result");
    }
    if (c.fn) {
      State post = bind(c, after, st);
      if (c.result) post.vars[c.result] = res;
      for (auto* e : c.ens) {
        auto g = clause(e, post, &pre);
        post.facts.push_back(g);
      }
      st.facts = post.facts;
    }
    return res;
  }

  // ---- statements ----
  State merge(State a, State b) {
    if (a.dead) return b;
    if (b.dead) return a;
    size_t n = 0;
    while (n < a.facts.size() && n < b.facts.size() && z3::eq(a.facts[n], b.facts[n])) ++n;
    z3::expr s = z.bool_const(nm("path").c_str());
    State r;
    r.facts.assign(a.facts.begin(), a.facts.begin() + n);
    for (size_t i = n; i < a.facts.size(); ++i) r.facts.push_back(z3::implies(s, a.facts[i]));
    for (size_t i = n; i < b.facts.size(); ++i) r.facts.push_back(z3::implies(!s, b.facts[i]));
    for (auto& [v, x] : a.vars) {
      auto it = b.vars.find(v);
      if (it == b.vars.end() || it->second.k != x.k) continue;
      r.vars[v] = pick(s, x, it->second);
    }
    return r;
  }
  void checkReturn(Val res, State& st, SourceLocation l) {
    Contract& c = contracts[fn->getCanonicalDecl()];
    if (!c.fn) return;
    std::vector<Val> args;
    for (auto* p : fn->parameters()) {
      bool byRef = p->getType()->isReferenceType();
      auto& from = byRef ? st.vars : entry;
      args.push_back(from.count(p) ? from[p] : Val{});
    }
    std::vector<Val> olds;
    for (auto* p : fn->parameters()) olds.push_back(entry.count(p) ? entry[p] : Val{});
    State old = bind(c, olds, st), post = bind(c, args, st);
    if (c.result && res.k != Val::Void) post.vars[c.result] = res;
    for (auto* e : c.ens) {
      auto g = clause(e, post, &old);
      need(post, g, l, "AG207", "can't prove `ensure(" + text(e) + ")` when returning here",
           "fix the code, or add a `require` or loop `invariant` that the prover can use");
    }
  }
  void havocMods(const Mods& m, State& st) {
    for (auto& [v, whole] : m.whole) {
      auto it = st.vars.find(v);
      if (it == st.vars.end()) continue;
      Val n = havoc(v->getType(), st, v->getNameAsString());
      if (!whole && n.k == Val::Vec) n.e[1] = it->second.e[1];
      it->second = n;
    }
  }
  void unsafeBlock(const CompoundStmt* b, State& st) {
    if (obligations) ++out.unsafeBlocks;
    struct Flow : RecursiveASTVisitor<Flow> {
      bool ret = false, bad = false;
      int loop = 0, sw = 0;
      bool TraverseLambdaExpr(LambdaExpr*) { return true; }
      bool VisitReturnStmt(ReturnStmt*) { return ret = true; }
      bool VisitGotoStmt(GotoStmt*) { return bad = true; }
      bool VisitIndirectGotoStmt(IndirectGotoStmt*) { return bad = true; }
      bool VisitLabelStmt(LabelStmt*) { return bad = true; }
      bool VisitCoroutineBodyStmt(CoroutineBodyStmt*) { return bad = true; }
      bool VisitBreakStmt(BreakStmt*) { if (!loop && !sw) bad = true; return true; }
      bool VisitContinueStmt(ContinueStmt*) { if (!loop) bad = true; return true; }
#define LOOP(T) bool Traverse##T(T* s) { ++loop; bool r = RecursiveASTVisitor::Traverse##T(s); --loop; return r; }
      LOOP(ForStmt) LOOP(WhileStmt) LOOP(DoStmt) LOOP(CXXForRangeStmt)
#undef LOOP
      bool TraverseSwitchStmt(SwitchStmt* s) { ++sw; bool r = RecursiveASTVisitor::TraverseSwitchStmt(s); --sw; return r; }
    } flow;
    flow.TraverseStmt(const_cast<CompoundStmt*>(b));
    if (flow.bad) no(b->getBeginLoc(), "jumping out of an `unsafe` block", "set a variable in the block and test it afterwards");
    Mods m;
    m.TraverseStmt(const_cast<CompoundStmt*>(b));
    havocMods(m, st);
    if (flow.ret) {
      State s = st;
      Val r;
      if (!fn->getReturnType()->isVoidType()) r = havoc(fn->getReturnType(), s, "result");
      checkReturn(r, s, b->getBeginLoc());
    }
  }
  void exec(const Stmt* s, State& st) {
    if (!s || st.dead) return;
    if (isUnsafe(s)) return unsafeBlock(cast<CompoundStmt>(s), st);
    if (auto* c = dyn_cast<CompoundStmt>(s)) {
      for (auto* x : c->body()) {
        if (obligations) {
          // Report a problem and go on, so that one run lists all of them.
          try { exec(x, st); }
          catch (Unsupported& u) {
            unsupported(u);
            Mods m;
            m.TraverseStmt(const_cast<Stmt*>(x));
            havocMods(m, st);
            if (auto* d = dyn_cast<DeclStmt>(x))
              for (auto* y : d->decls())
                if (auto* v = dyn_cast<VarDecl>(y); v && supported(v->getType())) st.vars[v] = havoc(v->getType(), st, v->getNameAsString());
            if (isa<ReturnStmt>(x)) st.dead = true;
          }
        } else exec(x, st);
      }
      return;
    }
    if (isa<NullStmt>(s)) return;
    if (auto* d = dyn_cast<DeclStmt>(s)) {
      for (auto* x : d->decls()) declare(x, st);
      return;
    }
    if (auto* r = dyn_cast<ReturnStmt>(s)) {
      Val v;
      if (r->getRetValue() && !fn->getReturnType()->isVoidType()) {
        if (!supported(fn->getReturnType()) || fn->getReturnType()->isReferenceType())
          no(r->getBeginLoc(), "this return type", "return an integer, a bool, a std::vector of integers or a plain struct by value");
        effects = true;
        v = ev(r->getRetValue(), st);
        effects = false;
        if (v.k == Val::Void) no(r->getBeginLoc(), "returning this value");
      } else if (r->getRetValue()) no(r->getBeginLoc(), "returning a void call");
      checkReturn(v, st, r->getBeginLoc());
      st.dead = true;
      return;
    }
    if (auto* i = dyn_cast<IfStmt>(s)) {
      if (i->getConditionVariable() || i->isConsteval()) no(i->getBeginLoc(), "this form of `if`");
      exec(i->getInit(), st);
      auto c = ev(i->getCond(), st).e[0];
      State a = st, b = st;
      a.facts.push_back(c);
      b.facts.push_back(!c);
      exec(i->getThen(), a);
      exec(i->getElse(), b);
      st = merge(a, b);
      return;
    }
    if (auto* w = dyn_cast<WhileStmt>(s)) {
      if (w->getConditionVariable()) no(w->getBeginLoc(), "this form of `while`");
      return loop(s, w->getCond(), nullptr, w->getBody(), nullptr, st);
    }
    if (auto* f = dyn_cast<ForStmt>(s)) {
      if (f->getConditionVariable()) no(f->getBeginLoc(), "this form of `for`");
      exec(f->getInit(), st);
      return loop(s, f->getCond(), f->getInc(), f->getBody(), nullptr, st);
    }
    if (auto* f = dyn_cast<CXXForRangeStmt>(s)) {
      if (f->getInit()) no(f->getBeginLoc(), "this form of `for`");
      return loop(s, nullptr, nullptr, f->getBody(), f, st);
    }
    if (isa<BreakStmt>(s) || isa<ContinueStmt>(s)) {
      if (loops.empty()) no(s->getBeginLoc(), "this jump");
      (isa<BreakStmt>(s) ? loops.back()->brk : loops.back()->cont).push_back(st);
      st.dead = true;
      return;
    }
    if (auto* e = dyn_cast<Expr>(s)) {
      if (markerName(e) == "__agenc_prove") {
        const Expr* g = markerArg(e);
        Val v;
        { bool ic = inClause; inClause = true; v = ev(g, st); inClause = ic; }
        need(st, v.e[0], g->getExprLoc(), "AG208", "can't prove `" + text(g) + "`", "prove a smaller step first, or fix the code");
        return;
      }
      effects = true;
      ev(e, st);
      effects = false;
      return;
    }
    no(s->getBeginLoc(), std::string("`") + text(s).substr(0, 40) + "`");
  }
  void declare(const Decl* x, State& st) {
    auto* v = dyn_cast<VarDecl>(x);
    if (!v) {
      if (isa<TypedefNameDecl>(x) || isa<StaticAssertDecl>(x) || isa<UsingDecl>(x) || isa<UsingDirectiveDecl>(x)) return;
      no(x->getLocation(), "this declaration");
    }
    std::string n = "`" + v->getNameAsString() + "`";
    if (v->getType()->isReferenceType()) no(v->getLocation(), "the reference variable " + n, "use the variable itself, or copy the value");
    if (v->isStaticLocal() || v->getTLSKind()) no(v->getLocation(), "the static variable " + n);
    if (!supported(v->getType()))
      no(v->getLocation(), "the type of " + n + " (`" + v->getType().getAsString(ctx.getPrintingPolicy()) + "`)",
         "safe code can use integers, bools, std::vector of integers and plain structs");
    if (!v->getInit())
      no(v->getLocation(), "the uninitialized variable " + n, "give it a starting value");
    effects = true;
    Val r = ev(v->getInit(), st);
    effects = false;
    if (r.k == Val::Void) no(v->getLocation(), "this initializer");
    st.vars[v] = r;
  }

  using Cand = std::function<z3::expr(State&)>;
  void loop(const Stmt* s, const Expr* cond, const Expr* inc, const Stmt* body, const CXXForRangeStmt* range, State& st) {
    std::vector<const Expr*> invs;
    std::vector<const Stmt*> rest;
    bool us = isUnsafe(body);
    if (auto* c = dyn_cast<CompoundStmt>(body); c && !us) {
      for (auto* x : c->body())
        if (rest.empty() && markerName(x) == "__agenc_invariant") invs.push_back(markerArg(x));
        else rest.push_back(x);
    } else rest.push_back(body);

    Mods m;
    m.TraverseStmt(const_cast<Stmt*>(body));
    if (cond) m.TraverseStmt(const_cast<Expr*>(cond));
    if (inc) m.TraverseStmt(const_cast<Expr*>(inc));

    const VarDecl *rv = nullptr, *item = nullptr;
    if (range) {
      rv = Mods::base(range->getRangeInit());
      item = range->getLoopVariable();
      if (!rv || !st.vars.count(rv) || st.vars[rv].k != Val::Vec)
        no(range->getBeginLoc(), "looping over `" + text(range->getRangeInit()) + "`", "loop over a std::vector variable");
      if (item->getType()->isReferenceType() && !item->getType()->getPointeeType().isConstQualified())
        no(item->getLocation(), "a changeable reference as the loop variable", "loop over the index and assign to `" + rv->getNameAsString() + "[i]`");
      if (!supported(item->getType()) || !ctx.hasSameUnqualifiedType(item->getType().getNonReferenceType(), *vecElem(rv->getType())))
        no(item->getLocation(), "this loop variable type", "use `auto` or the element type");
      if (m.whole.count(rv)) {
        report({line(range->getBeginLoc()), "AG209", "`" + rv->getNameAsString() + "` is changed while the loop is going over it",
                "collect the changes in another vector, or loop over the index", ""});
      }
    }

    auto invVal = [&](const Expr* e, State& x) {
      bool ic = inClause; inClause = true;
      Val v = ev(e, x);
      inClause = ic;
      return v.e[0];
    };
    auto checkInvs = [&](State& x, const char* when) {
      if (x.dead) return;
      for (auto* e : invs) {
        auto g = invVal(e, x);
        need(x, g, e->getExprLoc(), "AG210", "can't prove `invariant(" + text(e) + ")` " + when,
             "adjust the invariant so it holds before the loop and after every pass");
      }
    };
    checkInvs(st, "before the loop starts");

    // Simple facts guessed for the loop; only those that hold survive.
    std::vector<Cand> cands;
    for (auto& [v, whole] : m.whole) {
      auto it = st.vars.find(v);
      if (it == st.vars.end() || it->second.k != Val::Int) continue;
      z3::expr start = it->second.e[0];
      const VarDecl* vv = v;
      cands.push_back([=](State& x) { return x.vars[vv].e[0] >= start; });
      cands.push_back([=](State& x) { return x.vars[vv].e[0] <= start; });
    }
    for (auto& [v, whole] : m.whole) {
      auto it = st.vars.find(v);
      if (!whole || it == st.vars.end() || it->second.k != Val::Vec) continue;
      z3::expr start = it->second.e[1];
      const VarDecl* vv = v;
      cands.push_back([=](State& x) { return x.vars[vv].e[1] >= start; });
      cands.push_back([=](State& x) { return x.vars[vv].e[1] <= start; });
    }
    std::function<void(const Expr*)> fromCond = [&](const Expr* c) {
      if (auto* b = dyn_cast<BinaryOperator>(c->IgnoreParenImpCasts())) {
        if (b->getOpcode() == BO_LAnd) { fromCond(b->getLHS()); fromCond(b->getRHS()); return; }
        if (!b->isRelationalOp() && b->getOpcode() != BO_NE) return;
        const Expr *l = b->getLHS(), *r = b->getRHS();
        bool gt = b->getOpcode() == BO_GT || b->getOpcode() == BO_GE;
        cands.push_back([=, this](State& x) {
          auto p = clause(l, x), q = clause(r, x);
          if (!p.is_int() || !q.is_int()) return z.bool_val(true);
          return gt ? p >= q : p <= q;
        });
      }
    };
    if (cond) fromCond(cond);

    auto hv = [&](State& x) { havocMods(m, x); };
    // One pass over the loop body from an arbitrary point. Returns the state
    // after the increment, and fills `exit`.
    auto pass = [&](State& exit) {
      State h = st;
      hv(h);
      for (auto& c : cands) h.facts.push_back(c(h));
      for (auto* e : invs) { auto g = clause(e, h); h.facts.push_back(g); }
      State b = h;
      if (range) {
        z3::expr k = z.int_const(nm("k").c_str());
        Val v = b.vars[rv];
        State e = h;
        b.facts.push_back(k >= 0 && k < v.e[1]);
        auto el = z3::select(v.e[0], k);
        b.facts.push_back(inRange(el, *vecElem(rv->getType())));
        b.vars[item] = {Val::Int, {el}};
        exit = e;
      } else {
        z3::expr c = cond ? ev(cond, b).e[0] : z.bool_val(true);
        exit = b;
        if (cond) exit.facts.push_back(!c); else exit.dead = true;
        b.facts.push_back(c);
      }
      Loop lp;
      loops.push_back(&lp);
      try {
        for (auto* x : rest) {
          if (obligations && !us) {
            // reuse the block logic so that errors inside a loop are all listed
            try { exec(x, b); } catch (Unsupported& u) { unsupported(u); Mods mm; mm.TraverseStmt(const_cast<Stmt*>(x)); havocMods(mm, b); if (isa<ReturnStmt>(x)) b.dead = true;
              if (auto* d = dyn_cast<DeclStmt>(x)) for (auto* y : d->decls()) if (auto* vd = dyn_cast<VarDecl>(y); vd && supported(vd->getType())) b.vars[vd] = havoc(vd->getType(), b, vd->getNameAsString()); }
          } else exec(x, b);
        }
      } catch (...) { loops.pop_back(); throw; }
      loops.pop_back();
      for (auto& c : lp.cont) b = merge(b, c);
      if (inc && !b.dead) { effects = true; ev(inc, b); effects = false; }
      for (auto& x : lp.brk) exit = merge(exit, x);
      return b;
    };

    // Keep the guesses that hold at the start and survive every pass.
    {
      std::vector<Cand> ok;
      for (auto& c : cands) { State x = st; auto g = c(x); if (holds(x, g)) ok.push_back(c); }
      cands = ok;
      bool saved = obligations;
      obligations = false;
      try {
        for (bool again = true; again && !cands.empty();) {
          again = false;
          State ex;
          State b = pass(ex);
          if (b.dead) break;
          ok.clear();
          for (auto& c : cands) { State x = b; auto g = c(x); if (holds(x, g)) ok.push_back(c); else again = true; }
          cands = ok;
        }
      } catch (Unsupported&) { cands.clear(); effects = false; inClause = false; oldState = nullptr; }
      obligations = saved;
    }
    State exit;
    State b = pass(exit);
    checkInvs(b, "after a pass through the loop");
    // Drop variables that only exist inside the loop.
    State r;
    r.facts = exit.facts;
    r.dead = exit.dead;
    for (auto& [v, x] : exit.vars) if (st.vars.count(v)) r.vars[v] = x;
    st = r;
  }

  // ---- whole functions ----
  void unsupported(const Unsupported& u) {
    effects = false; inClause = false; oldState = nullptr;
    if (reported.size() > 200) return;
    report({line(u.loc), "AG301", u.what + " isn't supported in safe code", u.hint, ""});
  }
  // Clauses must make sense on their own: no out-of-range access, no overflow.
  void checkContract(const FunctionDecl* f, Contract& c) {
    fn = f;
    obligations = true;
    inClause = true;
    try {
      State pre;
      for (auto* p : c.fn->parameters()) if (supported(p->getType())) pre.vars[p] = havoc(p->getType(), pre, p->getNameAsString());
      for (auto* e : c.req) { auto g = ev(e, pre).e[0]; pre.facts.push_back(g); }
      State post = pre;
      for (auto* p : c.fn->parameters())
        if (supported(p->getType()) && p->getType()->isReferenceType() && !p->getType()->getPointeeType().isConstQualified())
          post.vars[p] = havoc(p->getType(), post, p->getNameAsString());
      if (c.result) {
        if (!supported(c.result->getType())) no(c.result->getLocation(), "a clause on a function with this return type", "");
        post.vars[c.result] = havoc(c.result->getType(), post, "result");
      }
      oldState = &pre;
      for (auto* e : c.ens) {
        State s = pre; oldState = &s;
        auto g = ev(e, post).e[0];
        post.facts.push_back(g);
      }
    } catch (Unsupported& u) { unsupported(u); }
    oldState = nullptr;
    inClause = false;
  }
  void checkBody(const FunctionDecl* f) {
    fn = f;
    entry.clear();
    loops.clear();
    obligations = true;
    Contract& c = contracts[f->getCanonicalDecl()];
    State st;
    try {
      for (auto* p : f->parameters()) {
        if (p->getType()->isRValueReferenceType()) continue;
        if (supported(p->getType())) st.vars[p] = havoc(p->getType(), st, p->getNameAsString());
      }
      entry = st.vars;
      if (c.fn) {
        std::vector<Val> a;
        for (auto* p : f->parameters()) a.push_back(entry.count(p) ? entry[p] : Val{});
        State s = bind(c, a, st);
        for (auto* e : c.req) { auto g = clause(e, s); s.facts.push_back(g); }
        st.facts = s.facts;
      }
      exec(f->getBody(), st);
      if (!st.dead) {
        Val r;
        if (f->isMain()) r = {Val::Int, {z.int_val(0)}};
        else if (!f->getReturnType()->isVoidType())
          need(st, z.bool_val(false), f->getBody()->getEndLoc(), "AG211",
               "can't prove that `" + f->getNameAsString() + "` always returns a value", "add a `return` at the end");
        if (f->isMain() || f->getReturnType()->isVoidType()) checkReturn(r, st, f->getBody()->getEndLoc());
      }
    } catch (Unsupported& u) { unsupported(u); }
  }

  std::vector<const FunctionDecl*> bodies;
  const FunctionDecl* last = nullptr;
  void collect(const DeclContext* dc) {
    auto& sm = ctx.getSourceManager();
    for (auto* d : dc->decls()) {
      if (d->isImplicit() || !sm.isWrittenInMainFile(sm.getExpansionLoc(d->getLocation()))) continue;
      if (auto* nd = dyn_cast<NamedDecl>(d); nd && !isa<FunctionDecl>(d) && nd->getNameAsString().rfind("__agenc_", 0) == 0) continue;
      if (auto* f = dyn_cast<FunctionDecl>(d)) {
        std::string n = f->getNameAsString();
        if (n.rfind("__agenc_contract_", 0) == 0) { attach(f); continue; }
        if (n.rfind("__agenc_", 0) == 0) continue;
        last = f;
        if (isa<CXXMethodDecl>(f)) { refuse(f, "the member function `" + n + "`"); continue; }
        auto& c = contracts[f->getCanonicalDecl()];
        c.declared = true;
        if (f->doesThisDeclarationHaveABody()) { c.hasBody = true; bodies.push_back(f); }
        else if (f->hasAttr<AliasAttr>() || f->isDeleted()) refuse(f, "this declaration");
      } else if (auto* x = dyn_cast<NamespaceDecl>(d)) {
        if (x->isStdNamespace() || x->getName() == "std") refuse(d, "adding to namespace std");
        collect(x);
      } else if (auto* x = dyn_cast<LinkageSpecDecl>(d)) collect(x);
      else if (auto* v = dyn_cast<VarDecl>(d)) {
        if (!(v->getType().isConstQualified() && isInt(v->getType()) && v->hasInit() && v->hasConstantInitialization()))
          refuse(v, "the global variable `" + v->getNameAsString() + "`", "pass it as a parameter, or make it a constant integer");
      } else if (isa<TypedefNameDecl>(d) || isa<UsingDecl>(d) || isa<UsingShadowDecl>(d) || isa<UsingDirectiveDecl>(d) || isa<EmptyDecl>(d) || isa<StaticAssertDecl>(d) || isa<NamespaceAliasDecl>(d))
        continue;
      else if (auto* r = dyn_cast<CXXRecordDecl>(d)) {
        // Only the declaration of a type; safe code can't use it yet.
        if (r->isCompleteDefinition() && !plainDecl(r))
          refuse(d, "the type `" + r->getNameAsString() + "`", "use a plain struct whose fields are integers, bools, vectors of integers or other plain structs");
      } else if (isa<TemplateDecl>(d)) refuse(d, "this template", "put templates in a C++ header and use them inside `unsafe { }`");
      else refuse(d, "this declaration");
    }
  }
  void refuse(const Decl* d, const std::string& what, const std::string& hint = "") {
    unsupported({d->getLocation(), what, hint.empty() ? "use a plain function" : hint});
  }
  void attach(const FunctionDecl* m) {
    if (!last) return;
    auto& c = contracts[last->getCanonicalDecl()];
    if (c.fn) {
      report({line(last->getLocation()), "AG106", "`" + last->getNameAsString() + "` has clauses in two places", "keep them on one declaration", ""});
      return;
    }
    c.fn = m;
    for (auto* s : cast<CompoundStmt>(m->getBody())->body()) {
      if (markerName(s) == "__agenc_require") c.req.push_back(markerArg(s));
      if (auto* in = dyn_cast<CompoundStmt>(s))
        for (auto* x : in->body()) {
          if (auto* ds = dyn_cast<DeclStmt>(x)) c.result = cast<VarDecl>(ds->getSingleDecl());
          if (markerName(x) == "__agenc_ensure") c.ens.push_back(markerArg(x));
        }
    }
  }
  void run() {
    collect(ctx.getTranslationUnitDecl());
    for (auto& [f, c] : contracts) {
      if (c.fn) checkContract(f, c);
      if (c.fn && !c.hasBody) out.trusted.push_back(f->getNameAsString());
    }
    for (auto* f : bodies) checkBody(f);
  }
};

struct Collect : DiagnosticConsumer {
  VerifyResult& out;
  explicit Collect(VerifyResult& o) : out(o) {}
  void HandleDiagnostic(DiagnosticsEngine::Level l, const Diagnostic& d) override {
    if (l < DiagnosticsEngine::Error) return;
    llvm::SmallString<128> s;
    d.FormatDiagnostic(s);
    int ln = 0;
    if (d.hasSourceManager() && d.getLocation().isValid()) {
      auto p = d.getSourceManager().getPresumedLoc(d.getSourceManager().getExpansionLoc(d.getLocation()));
      if (p.isValid()) ln = (int)p.getLine();
    }
    std::string m(s);
    for (size_t p; (p = m.find("__agenc_")) != std::string::npos;) m.erase(p, 8);
    out.diags.push_back({ln, "AG100", "C++ error: " + m, "", ""});
  }
};
}  // namespace

VerifyResult verify(const std::string& analysis, const std::string& file, const std::vector<std::string>& clangArgs) {
  VerifyResult r;
  Collect diag(r);
  std::vector<std::string> args{"-xc++", "-std=c++20", "-w", "-resource-dir", AGENC_CLANG_RES};
  args.insert(args.end(), clangArgs.begin(), clangArgs.end());
  auto ast = tooling::buildASTFromCodeWithArgs(analysis, args, file, "agenc", std::make_shared<PCHContainerOperations>(),
                                               tooling::getClangStripDependencyFileAdjuster(), tooling::FileContentMappings(), &diag);
  if (!ast && r.diags.empty()) r.diags.push_back({0, "AG100", "Clang could not read this file", "", ""});
  if (!r.diags.empty()) return r;
  Verifier v(ast->getASTContext(), r);
  try { v.run(); }
  catch (z3::exception& e) { r.diags.push_back({0, "AG900", std::string("the prover failed: ") + e.msg(), "please report this", ""}); }
  return r;
}
