# 里程碑 251　辨識並投影原始 CNF 上的連號 XOR 配對

里程碑 #251｜依賴深度 D=27（較上一筆 +0）

- `hasXorHeader_exact` 證明，通過檢查的參數所要求的配對子句全部實際出現在輸入裡。候選上限與每次檢查的掃描長度都由輸入子句數決定。
- `xorProject_of_detected_exact` 證明改寫保留所有高位變數的可延伸賦值。`reduceXorHeader_sat` 證明自動前處理對任意 CNF 保持可滿足性。沒有符合條件的參數時，程序回傳原輸入。
- `reduceXorHeader_fixture` 證明原交叉次序反例的 CNF 整族都可化為空公式，無需另給配對參數。`reduceXorHeader_poly` 對二進位原始輸入證明確定性多項式時間。消去條件仍限定於實際出現的連號反相配對，殘餘求解的完整時間界仍待證。
