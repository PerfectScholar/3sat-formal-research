# 里程碑 247　完整額度求解器中的支配剪枝

里程碑 #247｜依賴深度 D=27（較上一筆 +0）

- `decidePrunedListedPoly_poly` 核驗包含切點生成、支配剪枝和額度檢查的完整機器時間。對每個固定額度次數，時間為原混合清單編碼長度的多項式。回傳布林值時的正確性見 `decidePrunedListedCapped_exact`。
- 每個切點的剪枝表編碼長度都不超過舊表。同一額度下，原求解器能回傳布林答案時，新求解器也回傳同一答案。見 `pruned_encoding_le_full`、`decidePrunedListedCapped_of_success`。
- Lean 執行測試在八條正二元子句的同一切點得到 256 列與 1 列。10,000 位元額度下，原程序回傳未知，剪枝程序回傳可滿足。八組互斥二元條件在同一額度下仍使兩者回傳未知。
