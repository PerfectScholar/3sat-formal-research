# 里程碑 213　副本一致性的精確列數

里程碑 #213｜依賴深度 D=27（較上一筆 +0）

- 可區分因子座標的線性簽名會保留被排除的唯一點。任何非零平移都會把某個局部模型移到那個點。因此，同極性的三元子句因子在原始連結方程下沒有非零簽名週期。見 `rigid_of_missing_point`、`encoded_clause_rigid`。
- 原始編碼執行 `Periods.saturate` 後，共用方程的模型恰為每個來源變數的副本彼此一致。主變數的值可以獨立取捨。見 `encoded_saturate_copyConsistent`。
- 若共有 (M) 個出現位置及 (V) 個相異來源變數，為每個變數保留一個錨定副本後，精確需要 (M-V) 條獨立等式。Lean 證明這個數值正是原始週期消去再壓縮所得的列數。見 `copyRows_minimal`、`compact_period_rows`。

下一步需核對實際 `checkRows` 的平行片合併和商改寫，以及 `selectBlock` 的座標像比較。現有定理只確定原始週期消去和其獨立基底的列數。
