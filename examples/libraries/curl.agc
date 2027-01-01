// build with: -lcurl
#include <curl/curl.h>
int main() {
    bool ok = false;
    unsafe { CURL* c = curl_easy_init(); ok = c != nullptr; curl_easy_cleanup(c); }
    if (ok) return 0;
    return 1;
}
