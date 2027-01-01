// AG210
int main() { int s = 0; for (int i = 0; i < 5; ++i) invariant(s == 0) { s = 1; } return 0; }
