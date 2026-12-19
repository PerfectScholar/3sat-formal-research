# 里程碑 280　由原始 CNF 實現寬度二奇偶公式

里程碑 #280｜依賴深度 D=27（較上一筆 +0）

- `materialize_exact` 將寬度二奇偶公式放回普通 3-CNF，並保留所有原變數賦值的延伸關係。每對非空雙變數支撐使用一層 XOR，空支撐共用兩層常數電路，單變數測試直接讀取原變數。
- `materialize_discovered`、`materialize_strip` 及 `materialize_compile` 證明實際辨識器接受這個構造，恰好辨識指定的定義並保留原本的短子句。`materialize_compiled_eval` 與 `materialize_compiled_sat` 核對編譯輸出的逐賦值語意與可滿足性。
- 含重複變數的兩個三文字子句實測產生 28 個普通子句，經 `compileVisible` 回到四個二測試子句，其中保留空支撐的常值測試。二進位構造成本界另行核驗。
