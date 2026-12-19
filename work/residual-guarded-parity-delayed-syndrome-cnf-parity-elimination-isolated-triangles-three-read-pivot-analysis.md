# 里程碑 298　保寬度與三次出現的精確消元

里程碑 #298｜依賴深度 D=27（較上一筆 +0）

- `finishThreeRead_preserves`、`finishThreeRead_fixed` 和 `finishThreeRead_sat` 證明，每次只執行減少子句且保持寬度與三次出現界的投影，能在初始子句數輪內達到共同固定點並保持可滿足性。
- `solveThreeRead_exact` 和 `solveThreeRead_poly` 證明接上既有閉包後，整體程序有二進位多項式時間界，回傳布林值時答案正確。
- `overlappingThree_decided` 核驗有重疊子句尾的三個子句，原閉包回傳 `none`，新增路徑回傳 `some true`。`capEscape_refused` 核驗第 297 筆互不重複複製的八子句仍沒有可執行的首步。
