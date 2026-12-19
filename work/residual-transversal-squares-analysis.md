# 里程碑 #239　每個非孤立衝突分量都是四環時的難度

**研究問題**　#237 的四點上界允許多種分量。若每個非孤立分量都補成 (K_{2,2})，能否在搜尋前把每個分量的局部選擇併成一個布林值？併完後是否仍有原本的難度？

- `complete_sat`、`complete_squares`。在每個變數至多出現三次的來源中，同時出現正負兩種極性的變數，其兩側的原出現數只能是 `(1,1)`、`(1,2)` 或 `(2,1)`。每側缺一點時補一點，並把這個新點和兩個私有孤立點放入新三元組。原解可以用其中一個孤立點滿足新組，反向則投影到原組。每個變數補成互不重疊的四環，原本只有單一極性的出現仍是孤立點。
- `pad_exactSquares`。用 #237 搬移禁選點的構造補滿原短組。每個補位引入四個私有三元組、三個四環和一個孤立點。Lean 核驗分組互斥、所有邊的端點都入組，以及四環之間沒有共用點。
- `sides_exact`。每個四環可選定二分的一側；每組須有孤立點或落在已選側的頂點。任意獨立橫截集都能延伸成這種選側表示，任意滿足全部組的選側也給出獨立橫截集。#238 的三點情況可以用 Hall 定理替不同組找不同分量。這裡的一個四環雖然可以同時照顧兩組，但它能照顧哪兩組取決於選了哪一側。`threeSquares_noTransversal` 已核驗這類全域耦合可使實例無解。
- `reduceSquares_exact`、`reduceSquares_poly`、`squareDecision_hard`。從二進位有界出現 3-SAT 歸約，時間界包含來源檢查、辨識混合極性、原出現查詢、缺位補齊、組及邊的輸出。這證明結構統一與局部選擇合併後仍為 NP 困難。任意 3-SAT 的確定性多項式時間界仍待證明。

重跑入口為 `work/check-research-lean.ps1`。先依序重跑 `ResidualConflictTransversalNative`、`ResidualTransversalPaddingShape`、`ResidualTransversalPaddingNative` 和 `ResidualTransversalFourComponents`，再依序檢查 `ResidualTransversalSquares`、`ResidualTransversalSquareCompletion`、`ResidualTransversalSquareShape`、`ResidualTransversalSquarePadding` 和 `ResidualTransversalSquareNative`。各模組原始碼在 `outputs/`，執行時以 `-Source` 指定相應的 `.lean` 路徑。
