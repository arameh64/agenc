#include <vector>
int get(const std::vector<int>& v, size_t i)
    require(i < v.size())
    ensure(result == v[i])
{
    return v[i];
}
int main() {
    std::vector<int> v{1, 2, 3};
    return get(v, 2) - 3;
}
