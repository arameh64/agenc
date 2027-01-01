// AG207
bool withdraw(int& balance, int amount) require(balance >= 0 && amount >= 0) ensure(balance >= 0) { balance -= amount; return true; }
int main() { return 0; }
