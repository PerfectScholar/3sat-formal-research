# 里程碑 250　以帶符號代換投影 XOR 配對

里程碑 #250｜依賴深度 D=27（較上一筆 +0）

- 把低位變數 `i` 代換成 `¬(n+i)`。給定任何高位賦值，`xorProject_exact` 證明改寫後的 CNF 成立，當且僅當該賦值能延伸成 XOR 配對與任意周圍 CNF 的共同模型。`xor_restore_unique` 給出唯一的延伸。
- `xorProject_drop_constraints` 證明原來的 `2n` 條配對子句全部變成恆真式而刪除。`xorProject_scope`、`xorProject_size` 和 `xorProject_width` 證明輸出只含高位變數，且周圍 CNF 的子句數及寬度不增加。
- `xorProject_poly` 證明給定配對參數與二進位 CNF 時，整個投影具有確定性多項式時間證書。此結果仍需配對資訊，並留下改寫後任意殘餘的完整時間界。
