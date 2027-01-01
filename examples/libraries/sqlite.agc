// build with: -lsqlite3
#include <iostream>
#include <sqlite3.h>

int countRows() {
    int rows = 0;
    unsafe {
        sqlite3* db = nullptr;
        sqlite3_open(":memory:", &db);
        sqlite3_exec(db, "create table t(x); insert into t values (1), (2), (3);", nullptr, nullptr, nullptr);
        sqlite3_stmt* q = nullptr;
        sqlite3_prepare_v2(db, "select count(*) from t", -1, &q, nullptr);
        if (sqlite3_step(q) == SQLITE_ROW) rows = sqlite3_column_int(q, 0);
        sqlite3_finalize(q);
        sqlite3_close(db);
    }
    return rows;
}

int main() {
    int n = countRows();
    std::cout << n << " rows\n";
    if (n == 3) return 0;
    return 1;
}
