#include <boost/algorithm/string.hpp>
#include <string>
int main() {
    bool same = false;
    unsafe { std::string s = "AgenC"; boost::to_lower(s); same = s == "agenc"; }
    if (same) return 0;
    return 1;
}
