// AG205
struct P { int x; };
void both(P& a, P& b) ensure(a.x == 1) { b.x = 2; a.x = 1; }
int main() { P p{0}; both(p, p); return 0; }
