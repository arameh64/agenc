// AG208
struct P { int x; };
int main() { P p{0}; for (int i = 0; i < 3; ++i) { p.x = 1; } prove(p.x == 0); return 0; }
