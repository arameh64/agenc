// AG201
#include <vector>
int f(const std::vector<int>& v) { int last = 0; for (size_t i = 0; i <= v.size(); ++i) { last = v[i]; } return last; }
int main() { return 0; }
