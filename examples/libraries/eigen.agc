// build with: -I/usr/include/eigen3
#include <Eigen/Dense>
int main() {
    int d = 0;
    unsafe { Eigen::Matrix2i m; m << 1, 2, 3, 4; d = m.determinant(); }
    if (d == -2) return 0;
    return 1;
}
