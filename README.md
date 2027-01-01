# agenC

C++20 with a few added words, for AI coding agents. Code compiles only if the
compiler can prove its clauses and its memory safety. gcc then builds it.

Made as a class project, not for production.

- [docs/SKILL.md](docs/SKILL.md): the whole language on one page, for AI agents and people
- [examples/bank.agc](examples/bank.agc): the demo, and
  [bank_broken.agc](examples/bank_broken.agc), the same program with a bug that gets caught
- [examples/libraries](examples/libraries): SQLite, curl, OpenSSL, JSON, Eigen and Boost

agenC proves the source code. It trusts `unsafe` blocks, libraries, Clang, Z3
and gcc, and it doesn't prove that programs finish.

Build it on Ubuntu 24.04:

    apt install g++ cmake ninja-build clang-18 libclang-18-dev llvm-18-dev libz3-dev zlib1g-dev
    cmake -S . -B build -G Ninja && ninja -C build
    tests/run.sh $PWD/build/agenc

Run the demo:

    build/agenc build examples/bank.agc -o bank && ./bank
    build/agenc check examples/bank_broken.agc
