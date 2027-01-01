// Turns agenC source into C++. This only looks at tokens; Clang does the real
// parsing afterwards, so anything odd here ends up as a compile error there.
#include "agenc.h"
#include <cctype>
#include <map>
#include <set>

namespace {
struct Tok {
  enum K { Ident, Num, Str, Punct } k;
  size_t pos, len;
  int line;
  std::string s;
};

struct Lexer {
  const std::string& src;
  std::vector<Tok> toks;
  std::vector<Diag>& diags;

  void run() {
    size_t i = 0, n = src.size();
    int line = 1;
    bool bol = true;
    auto adv = [&](size_t to) {
      for (; i < to && i < n; ++i)
        if (src[i] == '\n') ++line;
    };
    auto idc = [](char c) { return std::isalnum((unsigned char)c) || c == '_' || (c & 0x80); };
    while (i < n) {
      char c = src[i];
      if (c == '\n') { adv(i + 1); bol = true; continue; }
      if (std::isspace((unsigned char)c)) { ++i; continue; }
      if (c == '/' && i + 1 < n && src[i + 1] == '/') {
        size_t e = i;
        while (e < n && !(src[e] == '\n' && src[e - 1] != '\\')) ++e;
        adv(e);
        continue;
      }
      if (c == '/' && i + 1 < n && src[i + 1] == '*') {
        size_t e = src.find("*/", i + 2);
        adv(e == std::string::npos ? n : e + 2);
        continue;
      }
      if (c == '#' && bol) { directive(i, line, adv); continue; }
      bol = false;
      size_t b = i;
      int l = line;
      if (std::isdigit((unsigned char)c)) {
        size_t e = i;
        while (e < n && (idc(src[e]) || src[e] == '.' || (src[e] == '\'' && e + 1 < n && idc(src[e + 1])))) ++e;
        adv(e);
        toks.push_back({Tok::Num, b, i - b, l, src.substr(b, i - b)});
        continue;
      }
      if (idc(c)) {
        size_t e = i;
        while (e < n && idc(src[e])) ++e;
        std::string id = src.substr(i, e - i);
        if (e < n && src[e] == '"' && !id.empty() && id.back() == 'R' && id.size() <= 3) {
          size_t p = src.find('(', e);
          if (p == std::string::npos) { adv(n); continue; }
          std::string close = ")" + src.substr(e + 1, p - e - 1) + "\"";
          size_t q = src.find(close, p);
          adv(q == std::string::npos ? n : q + close.size());
          toks.push_back({Tok::Str, b, i - b, l, "\"\""});
          continue;
        }
        adv(e);
        if (id.find("__agenc") != std::string::npos)
          diags.push_back({l, "AG101", "names containing `__agenc` are reserved for the compiler", "rename `" + id + "`", ""});
        toks.push_back({Tok::Ident, b, e - b, l, id});
        continue;
      }
      if (c == '"' || c == '\'') {
        size_t e = i + 1;
        while (e < n && src[e] != c) e += src[e] == '\\' ? 2 : 1;
        adv(e + 1);
        toks.push_back({Tok::Str, b, i - b, l, c == '"' ? "\"\"" : "''"});
        continue;
      }
      size_t len = (src.compare(i, 2, "::") == 0 || src.compare(i, 2, "->") == 0) ? 2 : 1;
      adv(i + len);
      toks.push_back({Tok::Punct, b, len, l, src.substr(b, len)});
    }
  }

  template <class F> void directive(size_t& i, int& line, F adv) {
    size_t n = src.size(), e = i;
    while (e < n && !(src[e] == '\n' && src[e - 1] != '\\')) ++e;
    std::string d = src.substr(i, e - i);
    size_t p = 1;
    while (p < d.size() && std::isspace((unsigned char)d[p])) ++p;
    size_t q = p;
    while (q < d.size() && std::isalpha((unsigned char)d[q])) ++q;
    std::string name = d.substr(p, q - p);
    // The checker reads the code with Clang and gcc builds it. Conditional code
    // could show each of them a different program, so it is refused.
    static const std::set<std::string> ok{"include", "define", "undef", "error", "warning", ""};
    bool once = name == "pragma" && d.find("once") != std::string::npos;
    if (!ok.count(name) && !once)
      diags.push_back({line, "AG102", "`#" + name + "` is not allowed in an agenC file",
                       "move conditional code into a C++ file or header and include that", ""});
    if (d.find("__agenc") != std::string::npos)
      diags.push_back({line, "AG101", "names containing `__agenc` are reserved for the compiler", "", ""});
    adv(e);
  }
};

struct Edit { size_t pos, del; std::string ins; };

std::string apply(const std::string& src, std::multimap<size_t, Edit>& edits) {
  std::string out;
  size_t at = 0;
  for (auto& [p, e] : edits) {
    if (p < at) continue;
    out.append(src, at, p - at);
    out += e.ins;
    at = p + e.del;
  }
  out.append(src, at, std::string::npos);
  return out;
}
}  // namespace

Lowered lower(const std::string& src, const std::string& file) {
  Lowered r;
  Lexer lx{src, {}, r.diags};
  lx.run();
  auto& t = lx.toks;
  std::multimap<size_t, Edit> ana, bld;
  auto both = [&](size_t pos, size_t del, const std::string& a, const std::string& b) {
    ana.insert({pos, {pos, del, a}});
    bld.insert({pos, {pos, del, b}});
  };
  auto blank = [&](size_t pos, size_t end) {
    std::string s = src.substr(pos, end - pos);
    for (char& c : s) if (c != '\n') c = ' ';
    return s;
  };
  auto lineDir = [&](int l) { return "\n#line " + std::to_string(l) + " \"" + file + "\"\n"; };
  auto match = [&](size_t i) {  // index of the bracket closing t[i]
    int d = 0;
    for (size_t j = i; j < t.size(); ++j) {
      if (t[j].k != Tok::Punct) continue;
      if (t[j].s == "(" || t[j].s == "[" || t[j].s == "{") ++d;
      if (t[j].s == ")" || t[j].s == "]" || t[j].s == "}") if (--d == 0) return j;
    }
    return t.size();
  };
  // Clause text with `old(` renamed, each piece on its original line.
  auto clauseText = [&](size_t open, size_t close) {
    std::string out;
    size_t at = t[open].pos;
    for (size_t j = open; j <= close; ++j)
      if (t[j].s == "old" && j + 1 <= close && t[j + 1].s == "(") {
        out.append(src, at, t[j].pos - at);
        out += "__agenc_old";
        at = t[j].pos + t[j].len;
      }
    out.append(src, at, t[close].pos + 1 - at);
    return lineDir(t[open].line) + "(bool" + out + ")";
  };

  struct Clause { bool ens; size_t open, close; };
  enum Scope { Decl, Body, Init };
  std::vector<Scope> scopes{Decl};
  std::vector<Clause> pending;
  size_t hdr = 0;  // first token of the current declaration
  int counter = 0;
  size_t fnParen = 0;
  bool haveParen = false;
  size_t endHdr = 0, endParen = 0;
  std::vector<Clause> endClauses;
  int fnDepth = -1;

  auto emitContract = [&](size_t h, size_t paren, std::vector<Clause>& cl, size_t endTok) {
    if (cl.empty()) return;
    int l = t[h].line;
    std::string ret;
    bool bad = false;
    for (size_t j = h; j + 1 < paren; ++j) {
      const std::string& s = t[j].s;
      if (s == "template" || s == "operator" || s == "auto" || s == "friend" || s == "virtual") bad = true;
      if (s == "[" && j + 1 < paren && t[j + 1].s == "[") { j = match(j); continue; }
      static const std::set<std::string> drop{"static", "inline", "extern", "constexpr", "\"\""};
      if (!drop.count(s)) ret += s + " ";
    }
    if (ret.empty() || t[paren - 1].k != Tok::Ident || (paren >= 2 && paren - 2 >= h && t[paren - 2].s == "::")) bad = true;
    if (bad) {
      r.diags.push_back({l, "AG103", "clauses are only supported on plain functions so far",
                         "use a non-template, non-member function with a written-out return type", ""});
      return;
    }
    size_t pc = match(paren);
    std::string params = src.substr(t[paren].pos, t[pc].pos + 1 - t[paren].pos);
    std::string s = lineDir(l) + "static void __agenc_contract_" + std::to_string(counter++) + params + "{";
    for (auto& c : cl) if (!c.ens) s += "__agenc_require" + clauseText(c.open, c.close) + ";";
    s += "{";
    if (ret != "void ") s += ret + "result = __agenc_any<" + ret + ">();";
    for (auto& c : cl) if (c.ens) s += "__agenc_ensure" + clauseText(c.open, c.close) + ";";
    size_t p = t[endTok].pos + 1;
    s += "}}" + lineDir(t[endTok].line);
    ana.insert({p, {p, 0, s}});
  };

  for (size_t i = 0; i < t.size(); ++i) {
    const std::string& s = t[i].s;
    Scope sc = scopes.back();
    bool call = i + 1 < t.size() && t[i + 1].s == "(";
    if (sc == Body && t[i].k == Tok::Ident) {
      std::string prev = i ? t[i - 1].s : "";
      if (s == "unsafe" && i + 1 < t.size() && t[i + 1].s == "{") {
        both(t[i].pos, t[i].len, "      ", "      ");
        ana.insert({t[i + 1].pos, {t[i + 1].pos, 1, "{__agenc_unsafe();"}});
      } else if (s == "prove" && call && prev != "." && prev != "->" && prev != "::") {
        size_t c = match(i + 1);
        if (c == t.size()) break;
        size_t e = t[c].pos + 1;
        both(t[i].pos, t[i].len, "__agenc_prove", blank(t[i].pos, t[i + 1].pos));
        bld.insert({t[i + 1].pos, {t[i + 1].pos, e - t[i + 1].pos, blank(t[i + 1].pos, e)}});
        i = c;
      } else if (s == "invariant" && call && prev == ")") {
        std::string inv;
        size_t j = i, e = 0;
        while (j + 1 < t.size() && t[j].s == "invariant" && t[j + 1].s == "(") {
          size_t c = match(j + 1);
          if (c == t.size()) break;
          inv += "__agenc_invariant" + clauseText(j + 1, c) + ";";
          e = t[c].pos + 1;
          j = c + 1;
        }
        if (j >= t.size() || t[j].s != "{") {
          r.diags.push_back({t[i].line, "AG104", "`invariant(...)` must be followed by a loop body in braces", "add `{ }` around the loop body", ""});
          break;
        }
        both(t[i].pos, e - t[i].pos, blank(t[i].pos, e), blank(t[i].pos, e));
        ana.insert({t[j].pos, {t[j].pos, 1, "{" + inv + lineDir(t[j].line)}});
        scopes.push_back(Body);
        i = j;
      }
      continue;
    }
    if (sc == Decl && t[i].k == Tok::Ident && (s == "require" || s == "ensure") && call && haveParen) {
      size_t c = match(i + 1);
      if (c == t.size()) break;
      pending.push_back({s == "ensure", i + 1, c});
      size_t e = t[c].pos + 1;
      std::string b = blank(t[i].pos, e);
      both(t[i].pos, e - t[i].pos, b, b);
      i = c;
      continue;
    }
    if (t[i].k != Tok::Punct) continue;
    if (sc == Decl && (s == "(" || s == "[")) {
      if (s == "(" && !haveParen) { haveParen = true; fnParen = i; }
      size_t c = match(i);
      if (c == t.size()) break;
      i = c;
      continue;
    }
    if (s == "{") {
      if (sc == Body || sc == Init) { scopes.push_back(sc); continue; }
      bool starter = false, eq = false;
      for (size_t j = hdr; j < i; ++j) {
        if (t[j].s == "(" || t[j].s == "[") { j = match(j); continue; }
        if (t[j].s == "namespace" || t[j].s == "class" || t[j].s == "struct" || t[j].s == "union" || t[j].s == "extern") starter = true;
        if (t[j].s == "=") eq = true;
      }
      if (haveParen && !eq) {
        endHdr = hdr; endParen = fnParen; endClauses = pending;
        fnDepth = (int)scopes.size();
        scopes.push_back(Body);
      } else if (starter && !eq) {
        scopes.push_back(Decl);
        hdr = i + 1;
      } else
        scopes.push_back(Init);
      pending.clear();
      haveParen = false;
      continue;
    }
    if (s == "}") {
      if (scopes.size() == 1) break;
      scopes.pop_back();
      if (fnDepth == (int)scopes.size()) {
        emitContract(endHdr, endParen, endClauses, i);
        endClauses.clear();
        fnDepth = -1;
      }
      if (scopes.back() == Decl && sc != Init) { hdr = i + 1; haveParen = false; }
      continue;
    }
    if (s == ";" && sc == Decl) {
      emitContract(hdr, fnParen, pending, i);
      pending.clear();
      hdr = i + 1;
      haveParen = false;
    }
  }
  if (!pending.empty())
    r.diags.push_back({t[pending[0].open].line, "AG105", "this clause is not attached to a function", "", ""});

  r.build = "#line 1 \"" + file + "\"\n" + apply(src, bld);
  r.analysis =
      "template<class T> T __agenc_any();template<class T> const T& __agenc_old(const T&);"
      "void __agenc_require(bool);void __agenc_ensure(bool);void __agenc_invariant(bool);"
      "void __agenc_prove(bool);void __agenc_unsafe();\n#line 1 \"" + file + "\"\n" + apply(src, ana);
  return r;
}
