# agenC language design

agenC is a language built on C++20. Code compiles only if the compiler can prove that it follows its own rules and uses memory safely. gcc then builds it like any C++ program.

## The language at a glance

A model that knows C++ only has to learn seven new words. Everything else is ordinary C++20, in files ending in `.agc`.

| Word | Where it goes | Meaning |
| --- | --- | --- |
| `require(...)` | After a function's parameters | The caller must prove this before the call |
| `ensure(...)` | After a function's parameters | The function must prove this when it returns |
| `result` | Inside `ensure` | The value being returned |
| `old(...)` | Inside `ensure` | A value as it was when the function started |
| `invariant(...)` | Before a loop body | True before the loop and after every pass |
| `prove(...)` | Any statement | A stepping stone that helps the prover |
| `unsafe { }` | Any block | Code the compiler doesn't check |

The word is `require`, not `requires`, because C++20 already uses `requires` for templates.

## What gets proved

If the compiler can't prove something, the code doesn't compile. There is no run-time fallback. If the compiler doesn't understand a piece of safe code, that is also an error, never a skip.

**Proved for all safe code, with no clauses needed**

- Every index is in range
- No signed integer overflow and no division by zero
- Every variable starts with a value, and every function returns one
- The memory rules in the next section hold

**Proved when you write it down**

- Every `require`, `ensure`, `invariant` and `prove`

**Trusted, not proved**

- Code inside `unsafe { }` and inside C and C++ libraries
- Clauses written for library functions
- Clang, the Z3 prover, gcc and the agenC checker itself

**Not covered**

- Whether a program ever finishes, or runs out of memory or stack
- Rules nobody wrote down

## Memory safety

Safe agenC follows Rust's main idea, that a value is either shared for reading or held by one writer, using C++ syntax people already know.

| Rule | In agenC |
| --- | --- |
| One owner | Each value belongs to one variable, and is freed when that variable ends |
| Borrow to read | `const T&` parameter |
| Borrow to change | `T&` parameter. The same variable can't be passed a second time by reference in that call |
| Copies | Assigning makes a full copy, so two variables never share memory |
| No dangling | A borrowed reference can't be stored or returned in the first version |
| No changing while looping | A vector can't grow or shrink while a `for (x : v)` loop is going over it |
| No manual memory | `new`, `delete` and raw pointers only inside `unsafe { }` |
| Threads | Only inside `unsafe { }` in the first version |

Not letting safe code store or return references is stricter than Rust. In exchange, agents never write lifetime annotations. Clang's own lifetime checker isn't enough, because it [doesn't enforce the one-writer rule](https://clang.llvm.org/docs/LifetimeSafety.html).

## Using C and C++ libraries

An agenC file includes library headers the usual way and links with the usual `-l` flags. The library itself needs no changes, but agenC can't prove what happens inside it. There are two ways to call one.

**In an `unsafe` block.** After the block, the compiler forgets what it knew about any variable the block may have changed. This example uses zlib:

```cpp
#include <vector>
#include <zlib.h>

unsigned long checksum(const std::vector<unsigned char>& data)
    require(data.size() < 4294967296)
{
    unsigned long sum = 0;
    unsafe { sum = crc32(0, data.data(), data.size()); }
    return sum;
}
```

**With clauses on the declaration.** Safe code can then call the function directly, and agenC believes the clauses:

```cpp
extern "C" int abs(int x) noexcept
    require(x > -2147483647 - 1)
    ensure(result >= 0);
```

A wrong clause here can break every guarantee that depends on it. So each build lists the functions it trusted and counts the `unsafe` blocks, and a person can review that short list.

Existing `.cpp` files can be linked in unchanged. Renaming one to `.agc` usually means editing it, because the stricter rules then apply.

## How the compiler works

```mermaid
flowchart LR
    A[agenC file] --> B[Clang reads it]
    B --> C[agenC checker<br>proves each rule with Z3]
    C -->|all proved| D[gcc builds the program]
    C -->|not proved| E[Error with a hint]
    E -->|the agent fixes it| A
```

The compiler is written in C++, because Clang's own libraries are. Using Clang to read the code means real C++ headers work without us writing a C++ parser. Once everything is proved, the clauses are removed and gcc sees ordinary C++.

## Made for AI agents

An agent works by writing code, reading the error and trying again, so the errors matter as much as the syntax. Each one gives the line, a fixed code, values that break the rule when the prover finds some, and something to try:

```
offbyone.agc:3: error AG201: can't prove that `i` is inside `v`
    fails when: i = 0, last = 0, v.size() = 0
    try: check the index first, or add `require(i < v.size())`, or a loop `invariant`
```

| Command | What it does |
| --- | --- |
| `agenc check file.agc` | Proves the code without building it |
| `agenc build file.agc -o app` | Proves it, then builds it with gcc |
| `agenc emit file.agc` | Prints the C++ that gcc would build |
| `--json` on `check` or `build` | Gives the same errors in a form tools can read |

A short [agenC skill](SKILL.md) goes with the compiler. It teaches the seven words, the memory rules and the common fixes, so a model can start without any training on agenC.

An agent can also cheat by weakening a clause until the code passes. The proof can't catch that, so people should review changes to clauses more closely than changes to code.

## First version, due 1 February

agenC is a minimal language for a class project, not for production. This version works today on 64-bit Linux.

| In safe code | Only in `unsafe { }` or a linked C++ file |
| --- | --- |
| Integers and bools | Decimal numbers |
| `std::vector` of integers | `std::string`, pointers, other containers |
| Plain structs | Classes, templates, lambdas |
| Functions, `if`, `while`, `for` | `switch`, exceptions, threads |
| Printing with `std::cout` | All other library calls, unless their declaration has clauses |
