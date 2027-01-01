#include <vector>
#include <cstdio>
int largest(const std::vector<int>& v)
    require(!v.empty())
    ensure(result >= v[0])
{
    int best = v[0];
    for (size_t i = 1; i < v.size(); ++i)
        invariant(best >= v[0])
    {
        if (v[i] > best) best = v[i];
    }
    return best;
}
int main() {
    std::vector<int> v;
    v.push_back(4);
    v.push_back(9);
    int m = largest(v);
    unsafe { std::printf("%d\n", m); }
    return 0;
}
