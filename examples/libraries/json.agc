#include <nlohmann/json.hpp>
int main() {
    int n = 0;
    unsafe { auto j = nlohmann::json::parse(R"({"items": [1, 2, 3]})"); n = (int)j["items"].size(); }
    if (n == 3) return 0;
    return 1;
}
