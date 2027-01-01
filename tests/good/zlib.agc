#include <vector>
#include <zlib.h>

unsigned long checksum(const std::vector<unsigned char>& data)
    require(data.size() < 4294967296)
{
    unsigned long sum = 0;
    unsafe { sum = crc32(0, data.data(), data.size()); }
    return sum;
}
int main() {
    std::vector<unsigned char> d{49, 50, 51};
    unsigned long c = checksum(d);
    return c == 2286445522 ? 0 : 1;
}
