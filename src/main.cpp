// The agenc command: checks an agenC file, then builds it with gcc.
#include "agenc.h"
#include <algorithm>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <sstream>
#include <sys/wait.h>
#include <unistd.h>

static std::string js(const std::string& s) {
  std::string o = "\"";
  for (unsigned char c : s) {
    if (c == '"' || c == '\\') { o += '\\'; o += c; }
    else if (c == '\n') o += "\\n";
    else if (c < 32) o += ' ';
    else o += c;
  }
  return o + "\"";
}

static int run(const std::vector<std::string>& a) {
  std::vector<char*> v;
  for (auto& s : a) v.push_back(const_cast<char*>(s.c_str()));
  v.push_back(nullptr);
  pid_t p = fork();
  if (p == 0) { execvp(v[0], v.data()); perror(v[0]); _exit(127); }
  int st = 0;
  if (p < 0 || waitpid(p, &st, 0) < 0) return 127;
  return WIFEXITED(st) ? WEXITSTATUS(st) : 128;
}

static int usage() {
  std::cerr << "usage:\n"
               "  agenc check FILE.agc [--json] [-Idir]\n"
               "  agenc build FILE.agc [-o OUT] [--json] [-Idir] [more .cpp/.c/.o/.a files] [-llib] [-Ldir]\n"
               "  agenc emit  FILE.agc      print the C++ that gcc would build\n";
  return 2;
}

int main(int argc, char** argv) {
  std::vector<std::string> a(argv + 1, argv + argc), clangArgs, gccArgs;
  if (a.size() < 2 || (a[0] != "check" && a[0] != "build" && a[0] != "emit")) return usage();
  std::string file, out;
  bool json = false;
  for (size_t i = 1; i < a.size(); ++i) {
    const std::string& s = a[i];
    if (s == "--json") json = true;
    else if (s == "-o" && i + 1 < a.size()) out = a[++i];
    else if (s.size() > 4 && s.substr(s.size() - 4) == ".agc" && file.empty()) file = s;
    else if (s.rfind("-I", 0) == 0 && s.size() > 2) { clangArgs.push_back(s); gccArgs.push_back(s); }
    else if ((s.rfind("-l", 0) == 0 || s.rfind("-L", 0) == 0) && s.size() > 2) gccArgs.push_back(s);
    else if (s[0] != '-') gccArgs.push_back(s);
    else { std::cerr << "agenc: unknown option " << s << "\n"; return usage(); }
  }
  if (file.empty()) return usage();
  std::ifstream in(file);
  if (!in) { std::cerr << "agenc: can't open " << file << "\n"; return 2; }
  std::stringstream ss;
  ss << in.rdbuf();

  Lowered l = lower(ss.str(), file);
  VerifyResult r;
  if (l.diags.empty()) r = verify(l.analysis, file, clangArgs);
  else r.diags = l.diags;
  std::stable_sort(r.diags.begin(), r.diags.end(), [](auto& x, auto& y) { return x.line < y.line; });

  bool ok = r.diags.empty();
  if (json) {
    std::cout << "{\"ok\":" << (ok ? "true" : "false") << ",\"proved\":" << r.proved << ",\"unsafe_blocks\":" << r.unsafeBlocks << ",\"trusted\":[";
    for (size_t i = 0; i < r.trusted.size(); ++i) std::cout << (i ? "," : "") << js(r.trusted[i]);
    std::cout << "],\"errors\":[";
    for (size_t i = 0; i < r.diags.size(); ++i) {
      auto& d = r.diags[i];
      std::cout << (i ? "," : "") << "{\"file\":" << js(file) << ",\"line\":" << d.line << ",\"code\":" << js(d.code)
                << ",\"message\":" << js(d.message) << ",\"hint\":" << js(d.hint) << ",\"example\":" << js(d.example) << "}";
    }
    std::cout << "]}\n";
  } else {
    for (auto& d : r.diags) {
      std::cerr << file << ":" << d.line << ": error " << d.code << ": " << d.message << "\n";
      if (!d.example.empty()) std::cerr << "    fails when: " << d.example << "\n";
      if (!d.hint.empty()) std::cerr << "    try: " << d.hint << "\n";
    }
    if (ok && a[0] != "emit") {
      std::cerr << "agenc: proved " << r.proved << " facts";
      if (r.unsafeBlocks) std::cerr << "; not checked: " << r.unsafeBlocks << " unsafe block(s)";
      if (!r.trusted.empty()) {
        std::cerr << "; trusted without proof:";
        for (auto& t : r.trusted) std::cerr << " " << t;
      }
      std::cerr << "\n";
    }
  }
  if (!ok) return 1;
  if (a[0] == "emit") { std::cout << l.build; return 0; }
  if (a[0] == "check") return 0;

  if (out.empty()) out = file.substr(0, file.size() - 4);
  char tmp[] = "/tmp/agencXXXXXX.cpp";
  int fd = mkstemps(tmp, 4);
  if (fd < 0) { perror("agenc"); return 2; }
  close(fd);
  std::ofstream(tmp) << l.build;
  std::string dir = file.find('/') == std::string::npos ? "." : file.substr(0, file.rfind('/'));
  // gcc may otherwise assume that every loop ends, which agenC doesn't prove.
  std::vector<std::string> g{"g++", "-std=c++20", "-O2", "-fno-finite-loops", "-iquote", dir, tmp, "-o", out};
  g.insert(g.end(), gccArgs.begin(), gccArgs.end());
  int rc = run(g);
  unlink(tmp);
  return rc;
}
