---
name: agenc
description: Use when writing or fixing agenC code (.agc files), a strict C++20 with proved clauses.
---
# Writing agenC

agenC is C++20 plus seven words. The compiler proves every clause and every
memory rule. If it can't, the code does not compile.

```cpp
#include <vector>

int find(const std::vector<int>& v, int key)
    require(v.size() < 1000000)
    ensure(result >= -1 && result < (int)v.size())
    ensure(result == -1 || v[result] == key)
{
    for (int i = 0; i < (int)v.size(); ++i) {
        if (v[i] == key) return i;
    }
    return -1;
}
```

| Word | Use |
| --- | --- |
| `require(c)` | after the parameters: the caller must prove `c` |
| `ensure(c)` | after the parameters: true whenever the function returns |
| `result`, `old(x)` | inside `ensure`: the returned value, and `x` at the start |
| `invariant(c)` | between a loop header and its `{`: true before the loop and after every pass |
| `prove(c);` | a statement that checks `c` at that point |
| `unsafe { }` | unchecked C++, for library calls |

## Safe code can use
- integers, `bool`, `std::vector` of integers, and plain structs of these
- functions, `if`, `while`, `for`, `for (int x : v)`, `break`, `continue`, `return`
- vector: `[]`, `size`, `empty`, `front`, `back`, `push_back`, `pop_back`, `clear`, `=`
- `std::cout <<` and `std::cerr <<` with text, integers and bools

Everything else goes in `unsafe { }` or in a linked `.cpp` file: strings,
decimals, pointers, classes, templates, lambdas, `switch`, `do`, and calls to
library functions.

## Rules
1. Give every variable a starting value.
2. Put `=`, `+=`, `++` and calls that change a parameter in their own statement.
3. Never pass the same variable twice by reference if the call can change it.
4. Don't change a vector inside `for (x : v)` over it. Loop over the index.
5. Callers only know what `ensure` says, not what the body does.
6. Clauses can't call functions, except `size()`, `empty()` and other vector reads.
7. No `#if`, global variables, or reference variables.
8. After `unsafe { }`, nothing is known about the variables it may have changed.
   Test them with an `if` before relying on them.

## Fixing errors
Run `agenc check file.agc --json`. Each error has a line, a code, values that
break the rule, and a hint.

| Code | Usual fix |
| --- | --- |
| AG201 index | test the index first, or add `require(i < v.size())` |
| AG202 overflow | bound the inputs: `require(a >= 0 && a <= 1000000)` |
| AG203 divide by zero | test the divisor first |
| AG205 passed twice | pass a copy |
| AG206 call | prove the `require` before the call with an `if` |
| AG207 ensure | fix the code first; only then consider the clauses |
| AG210 invariant | say what the loop keeps true, including limits on counters and sums |
| AG301 not supported | rewrite it, or use `unsafe { }` |

Don't weaken an `ensure` or move code into `unsafe` just to make an error go
away. Say so if a clause really has to change.

## Libraries
```cpp
#include <iostream>
#include <zlib.h>

int main() {
    unsigned long sum = 0;
    unsafe { sum = crc32(0, reinterpret_cast<const unsigned char*>("abc"), 3); }
    std::cout << sum << "\n";
    return 0;
}
```
Build with `agenc build file.agc -o app -lz`.
