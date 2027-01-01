// Shared types for the agenC compiler.
#pragma once
#include <string>
#include <vector>

struct Diag {
  int line = 0;
  std::string code;     // stable id, e.g. "AG201"
  std::string message;
  std::string hint;     // what to change, aimed at a coding agent
  std::string example;  // values that break the rule, if the prover found some
};

// Result of turning agenC source into C++.
struct Lowered {
  std::string analysis;  // C++ with the clauses kept as marker calls, for Clang
  std::string build;     // plain C++ with the clauses removed, for gcc
  std::vector<Diag> diags;
};

struct VerifyResult {
  std::vector<Diag> diags;
  int proved = 0;                    // number of facts proved
  std::vector<std::string> trusted;  // functions whose clauses are assumed
  int unsafeBlocks = 0;
};

Lowered lower(const std::string& src, const std::string& file);
VerifyResult verify(const std::string& analysis, const std::string& file,
                    const std::vector<std::string>& clangArgs);
