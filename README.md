# agenC

A small language for AI coding agents, built on C++20. Code compiles only if
the compiler can prove that it is correct by its own rules and memory safe.
A class project, not for production.

```cpp
int get(const std::vector<int>& v, size_t i)
    require(i < v.size())
    ensure(result == v[i])
{
    return v[i];
}
```

Build it and run the demo on Ubuntu 24.04:

    sudo apt install g++ cmake ninja-build clang-18 libclang-18-dev llvm-18-dev libz3-dev
    cmake -S . -B build -G Ninja && ninja -C build
    build/agenc build examples/bank.agc -o bank && ./bank

More: [design](docs/DESIGN.md) · [one-page guide for AI agents](docs/SKILL.md) · [examples](examples)
