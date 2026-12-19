# 里程碑 #241　把孤立選項納入四環

**研究問題**　#239 的歸約允許孤立點，包括用來安全滿足補位組的選項。能否讓每個頂點都屬於四環，同時保留每組恰三與原答案？

- `regularize_exact`。對一個孤立頂點 (v)，引入三個私有頂點 (a,b,c)。四環兩側為 ({v,a}) 與 ({b,c})，新增組為 ({a,b,c})。原解保持原選擇，替每個新增組選 (a)。反向截掉新增頂點，原組及原衝突仍都成立。#239 使用孤立點滿足新增組，這次同側的 (a) 承擔同一作用。
- `regularize_shape`。用分組頂點掃描衝突邊認出孤立點，四環原有頂點保留，新增四環兩兩不交。Lean 核驗每組仍恰三、分組互斥，而且分組頂點恰好是所有四環頂點。
- `reduceRegular_exact`、`reduceRegular_poly`、`regularDecision_hard`。從既有 #239 歸約複合，涵蓋孤立判定、編碼與新增組和衝突邊的確定性多項式位元成本。因此所有頂點都在四環的子類仍為 NP 困難。`threeIsolates_completed` 核驗三個孤立選項實例變成四個三元組及十二條衝突邊。

新增組的三個頂點仍位於同一個四環，因此這一筆允許 #240 的局部消去。使每個組恰跨三個不同四環的歸約，以及一般 3-SAT 的確定性多項式時間界，仍待核驗。

重跑入口為 `work/check-research-lean.ps1 -Source <模組路徑>`，依序檢查 `outputs/ResidualTransversalSquareRegular.lean` 與 `outputs/ResidualTransversalSquareRegularNative.lean`。
