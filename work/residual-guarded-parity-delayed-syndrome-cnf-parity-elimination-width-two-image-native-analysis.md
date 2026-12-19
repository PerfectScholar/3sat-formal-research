# 里程碑 281　實際編譯器輸出的寬度二障壁

里程碑 #281｜依賴深度 D=27（較上一筆 +0）

- `materialize_poly` 核驗原始 3-CNF 構造的二進位時間界。`reduceToImage_poly` 將歸約、構造與實際的 `compileVisible` 編譯接成單一多項式時間程序。
- `reduceToImage_short` 同時證明輸出確實可由原始 3-CNF 編譯而得，且每條子句至多兩項奇偶測試、每項至多兩個互異名稱。支撐上界由 `materialize_compiled_shape` 的逐名稱依賴證明給出。
- `compiledShortSAT_hard` 證明這個實際輸出子類的可滿足性為 NP 困難。`P_eq_NP_of_reachedShort_decider` 保留該子類的多項式求解器為前提，原有深度尺度沿用 `P_eq_NP_of_native_block_checker`。
