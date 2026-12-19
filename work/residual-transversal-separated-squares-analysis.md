# 里程碑 #242　每組都跨三個不同四環時的難度

**研究問題**　#240 可合併同側選項、刪除恆真組，再判定二元化的實例。若消除孤立點，並讓每組從一開始就分屬三個不同四環，四環問題是否仍能表達有界出現 3-SAT？

- `threePort_exact`。把一個原三元組換成五個新組，使用三個私有四環。每個新組恰含三點，至多有一個原頂點。三個原頂點全未選時，內部的循環蘊涵迫使三個選側一致，與兩個內部組的要求衝突。只要任一原頂點被選，便能用三種明列的私有選側之一補齊。這是 Berman、Karpinski 與 Scott 的平衡析取構造在四環圖上的實作。 [原論文 §2](https://eccc.weizmann.ac.il/report/2003/049/download/)
- `splitGroups_exact`、`splitGroups_shape`。各組使用獨立的私有四環，原衝突邊保留。Lean 核驗所有頂點仍在四環與唯一分組內，而且每個新組的三點屬於三個不同四環。#241 為孤立頂點新增的同環組也經相同構造拆開。原本可二元化的 `fourBlocks, threeSquares` 經重寫後仍無解，且每個新組都跨三個分量。
- `reduceTernarySquares_exact`、`reduceTernarySquares_poly`、`ternarySquareDecision_hard`。從既有二進位有界出現 3-SAT 歸約，位元時間界包括所有組的索引、私有頂點與衝突邊的輸出。故同側重複、同組相反兩側和孤立選項全數消除後，子類仍為 NP 困難。任意 3-SAT 的確定性多項式時間界仍未證明。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 檢查 `ResidualTransversalSquareRegular`、`ResidualTransversalSquareRegularNative`、`ResidualTransversalThreePorts`、`ResidualTransversalSplitGroups`、`ResidualTransversalSplitShape` 和 `ResidualTransversalSplitNative`。各模組原始碼位於 `outputs/`。
