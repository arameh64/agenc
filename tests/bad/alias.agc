// AG205
#include <vector>
void append(std::vector<int>& to, const std::vector<int>& from) { for (int x : from) { to.push_back(x); } }
int main() { std::vector<int> v{1}; append(v, v); return 0; }
