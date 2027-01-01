#include <cstdlib>
extern "C" int abs(int x) noexcept require(x > -2147483647 - 1) ensure(result >= 0);
int main() { int a = abs(-5); prove(a >= 0); return a - 5; }
