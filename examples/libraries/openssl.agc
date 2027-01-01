// build with: -lcrypto
#include <openssl/sha.h>
#include <vector>
int main() {
    std::vector<unsigned char> out(32);
    unsafe { SHA256(reinterpret_cast<const unsigned char*>("abc"), 3, out.data()); }
    if (!out.empty() && out[0] == 0xba) return 0;
    return 1;
}
