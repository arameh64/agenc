// AG208
struct P { int x; };
int main() { P p{0}; P q = p; q.x = 1; prove(p.x == 1); return 0; }
