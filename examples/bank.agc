// A small bank. Every function says what it needs and what it promises, and
// agenC proves that no balance can go negative and no money is lost.
#include <iostream>
#include <vector>

struct Transfer {
    int from;
    int to;
    int amount;
};

const int MAX_BALANCE = 1000000;

bool transfer(int& from, int& to, int amount)
    require(from >= 0 && from <= MAX_BALANCE)
    require(to >= 0 && to <= MAX_BALANCE)
    require(amount >= 0)
    ensure(from >= 0 && from <= MAX_BALANCE)
    ensure(to >= 0 && to <= MAX_BALANCE)
    ensure(from + to == old(from) + old(to))
{
    if (amount > from) return false;
    if (amount > MAX_BALANCE - to) return false;
    from -= amount;
    to += amount;
    return true;
}

int largest(const std::vector<int>& balances)
    require(!balances.empty())
    ensure(result >= balances[0])
{
    int best = balances[0];
    for (int b : balances)
        invariant(best >= balances[0])
    {
        if (b > best) best = b;
    }
    return best;
}

int main() {
    int alice = 100;
    int bob = 20;
    Transfer t{0, 1, 30};

    bool ok = transfer(alice, bob, t.amount);
    prove(alice + bob == 120);

    std::vector<int> balances{alice, bob};
    std::cout << "moved: " << ok << "\n";
    std::cout << "alice " << alice << ", bob " << bob << "\n";
    std::cout << "largest balance " << largest(balances) << "\n";
    return 0;
}
