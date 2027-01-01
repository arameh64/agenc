#include <iostream>
#include <vector>
struct Account { int id; int balance; };
struct Bank { std::vector<int> log; Account main; };
Account open(int id) ensure(result.id == id && result.balance == 0) { return Account{id, 0}; }
bool deposit(Account& a, int amount)
    require(a.balance >= 0 && a.balance <= 1000000)
    require(amount > 0 && amount <= 1000000)
    ensure(a.balance >= 0 && a.id == old(a.id))
    ensure(a.balance == old(a.balance) + (result ? amount : 0))
{
    if (amount > 1000000 - a.balance) return false;
    a.balance += amount;
    return true;
}
int main() {
    Account a = open(7);
    bool ok = deposit(a, 50);
    Bank b{{1, 2}, a};
    b.log.push_back(a.balance);
    b.log[0] = 5;
    b.main.balance = 3;
    Bank c = b;
    c.main.balance = 4;
    prove(b.main.balance == 3 && b.log.size() == 3 && b.log[0] == 5);
    int total = 0;
    for (size_t i = 0; i < b.log.size(); ++i) { if (b.log[i] > 3 && total < 100) ++total; }
    prove(b.main.balance == 3);
    std::cout << "balance " << a.balance << ' ' << ok << std::endl;
    return 0;
}
