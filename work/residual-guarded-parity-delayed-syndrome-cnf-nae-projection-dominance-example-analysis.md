# 里程碑 246　固定次序下消去指數多個可達狀態

里程碑 #246｜依賴深度 D=27（較上一筆 +0）

- 公式為 n 條互不共名的正二元子句，每條含一個先讀與一個後讀名稱。先讀完所有先讀名稱時，去重表至少有 2^n 列。對同一公式與同一切點，支配剪枝表恰有一列。見 `disjointOr_full_table_lower`、`disjointOr_pruned_singleton`。
- 查找與支配比較、維護不可比表及整個單步剪枝，皆有以當前表和切點資料編碼長度計費的原生多項式時間證書。見 `recordDominates_poly`、`pruneRecords_poly`、`extendPrunedTable_poly`。
- 此例驗證實際保留列的縮減。一般輸入的不可比表大小仍待定界。
