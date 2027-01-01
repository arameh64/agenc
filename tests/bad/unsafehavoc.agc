// AG208
int main() { int x = 1; unsafe { x = 2; } prove(x == 1); return 0; }
