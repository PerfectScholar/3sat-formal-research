# 折疊兩個鄰居並保留最小覆蓋預算

新版 #268 接續 #267 的六環與三角形。選定中心訊號 \(v\) 與兩個不同的鄰居 \(u,w\)。原分組須含只由 \(v,u\) 及只由 \(v,w\) 組成的兩個組。每個含 \(v\) 的組也須含 \(u\) 或 \(w\)。移除全部含 \(v\) 的組，將剩餘組中的 \(w\) 改成 \(u\)。外部組可以有任意寬度。

`fold_exact` 證明原問題在預算 \(k\) 內可覆蓋，等價於 \(k\ge1\) 且折疊後能用 \(k-1\) 個訊號覆蓋。如果原覆蓋選了 \(v\)，刪掉它並合併鄰居。如果未選 \(v\)，兩個二選一組迫使 \(u,w\) 都入選，此時合併省下一個。反向從殘餘覆蓋補一個訊號。若選了代表 \(u\)，補 \(w\)。否則補 \(v\)。每次成功折疊都嚴格減少組數。這些訊號是覆蓋問題的布林選項。原 3-SAT 的兩種文字符號在 `prepareThree` 中對應不同的訊號。

`cycle_shrinks` 對任意由兩兩不同訊號依序形成的環，證明一次折疊等價於縮短兩個頂點並付一個訊號。`cycle_budget` 由此得到 (n) 個頂點的最小預算為 \(\lceil n/2\rceil\)。這是對依順序寫出的環族定理。實際程序從原分組找候選，不要求輸入提供環順序。Lean 核驗先前停滯的三角形與六環分別清空至預算二和三。三條蘊涵組成的原始 3-SAT 環在 #267 回傳未知，這次回傳可滿足。四種符號組合的無解例仍回傳未知。

`extraOccurrence_changes_answer` 證明檢查所有中心出現是必要的。額外組 \(\{v,z\}\) 的兩個訊號都不在鄰居組 \(\{u,w\}\) 中。其餘外部組迫使 \(u,w\) 都入選。忽略檢查會錯誤地在預算二接受，實際上預算二無解。

`choose_poly` 的現行實作從 \(L\) 次訊號出現建立至多 \(L^3\) 個有序三元候選。每個候選檢查兩組見證和全部中心出現。`pickStep_poly` 在沒有折疊時使用 #267 的單組或雙組消去。`reduce_poly` 包含候選生成、未通過的測試、刪除、改名與名額累積。迴圈最多與原組數相同的輪次，迴圈狀態有相對於原編碼長度的二次空間界。`solve_poly` 計入二進位預算讀取與判定，`probeThree_poly` 再包含 #267 的原入口和從任意 3-SAT 準備分組的成本。一般 3-SAT 的統一固定多項式時間界仍待證明。

在 #267 的模組已可用時，使用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑。先編譯 `ResidualGuardSupportPackingNative` 與 `ResidualGuardSupportPackingExamples`。接著編譯 `ResidualGuardSupportFolding`、`ResidualGuardSupportFoldingRun`、`ResidualGuardSupportFoldingCycle`、`ResidualGuardSupportFoldingNative` 與 `ResidualGuardSupportFoldingExamples`。所有原始碼位於 `outputs/`。

目前的入口已接上新版 #269 的等價辨識器。重跑當前原始碼時，先核驗 #269 的兩個辨識模組，再核驗 `ResidualGuardSupportFoldingRun`。原三元枚舉仍可從 `Folding.choose` 重跑。[#269 重跑順序](residual-guard-support-folding-discovery-analysis.md)
