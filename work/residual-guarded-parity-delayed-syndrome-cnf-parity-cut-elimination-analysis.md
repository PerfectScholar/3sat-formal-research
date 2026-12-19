# 里程碑 261　把任意次序下界族投影成空公式

里程碑 #261｜依賴深度 D=27（較上一筆 +0）

- `numeric_header` 與 `numeric_bindings_independent` 證明第 258 筆的二進位 CNF 恰是所給各 XOR 定義的子句，且所有右側名稱都是保留端點。
- `numeric_projection_empty` 證明原本在任何次序有指數切點的整族輸入，在列舉之前就可由同步代換化為空公式。`numeric_projection_context` 證明接上任意 CNF 後，仍精確保持所有未消去名稱的可延伸賦值。
- 這項比較使用了該族的顯式定義列表。從任意二進位 CNF 擷取及驗證所需列表，仍是獨立的構造問題。
