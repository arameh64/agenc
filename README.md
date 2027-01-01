# agenC

C++20 with a few added words, for AI coding agents. Code compiles only if the
compiler can prove its clauses and its memory safety. gcc then builds it.

This is an early prototype. Safe code can use integers, bools and
`std::vector` of integers; everything else is refused or goes in `unsafe { }`.

Build it on Ubuntu 24.04:

    apt install g++ cmake ninja-build clang-18 libclang-18-dev llvm-18-dev libz3-dev zlib1g-dev
    cmake -S . -B build -G Ninja && ninja -C build
    tests/run.sh $PWD/build/agenc

Then `build/agenc build tests/good/max.agc -o max`.
