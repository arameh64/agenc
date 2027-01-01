bool withdraw(int& balance, int amount)
    require(balance >= 0 && amount >= 0)
    ensure(balance >= 0)
    ensure(balance == old(balance) - (result ? amount : 0))
{
    if (amount > balance) return false;
    balance -= amount;
    return true;
}
int main() {
    int b = 100;
    bool ok = withdraw(b, 30);
    prove(b >= 0);
    return ok ? 0 : 1;
}
