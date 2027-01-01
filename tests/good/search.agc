#include <vector>
int find(const std::vector<int>& v, int key)
    require(v.size() < 1000000)
    ensure(result >= -1 && result < (int)v.size())
    ensure(result == -1 || v[result] == key)
{
    int i = 0;
    while (i < (int)v.size()) {
        if (v[i] == key) return i;
        ++i;
    }
    return -1;
}
int main() { std::vector<int> v{5, 7}; return find(v, 5) == 0 ? 0 : 0; }
