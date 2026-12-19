# 用共同二文字背景消去變數

新版 #271 比對 #270 的 `fourSigns` 和 `eightSigns`。前者原式已是二文字。後者的八條三文字子句，固定任一個變數後，與它相接的子句在兩個分支都成為不可滿足的二文字公式。既有 `Twin.fold_holds` 已核驗相反尾端的合併。本次研究的是更廣的條件，即使兩個分支沒有可直接合併的尾端，能否用共同背景判定整體投影有二文字表示。

固定變數 \(v\)。令 \(B\) 為所有與 \(v\) 無關的二文字子句，\(T\) 為其餘與 \(v\) 無關的子句。令 \(L_b\) 為與 \(v\) 相接的子句在設定 \(v=b\) 後的限制。`summary_complete` 核驗在三文字以下的輸入中，辨識器接受當且僅當 \((B\land L_0)\lor(B\land L_1)\) 有等價的二文字公式 \(G\)。`output_exact` 證明可用 \(T\land G\) 取代原式的存在投影，保留每個外部賦值可延伸成模型的條件。反覆投影後，`rounds_exact` 同樣保留每個剩餘變數賦值的延伸條件。

`contextExample` 的局部投影是四個正文字的析取，Lean 用三個模型的逐座標多數決核驗它無等價二文字表示。共同背景有兩條蘊含，\(x_3\Rightarrow x_1\) 與 \(x_4\Rightarrow x_2\)。加入後，見證只需在背景下滿足 \(x_1\lor x_2\)，因此有等價的二文字表示，且新分支判定原式可滿足。`eightSigns` 的第一個投影已推得空子句，合併入口回傳不可滿足。`signCycle` 則是七個變數的純三文字例。每個樞紐都有可核驗的多數決反例，證明其兩分支沒有等價的二文字表示。這個分支仍回傳未知。

每一步成功後必消去一個變數，沒有新增變數。寬子句始終是原式子句的子序列。若原式共有 \(L\) 個文字出現，新的二文字部分至多 \(1+L+L^2\) 條。每次以當前摘要取代整個二文字部分，因此這個上界不會隨輪次相乘。以輸入位元長度 \(N\) 計，單輪狀態上界為 \((N+1+N+N^2)(8N+5)\) 位元。摘要辨識包含候選子句的二元蘊含檢查，覆蓋驗證仍會逐對檢查兩分支的子句，包括背景子句。`probeThree_poly` 的確定性多項式位元時間界涵蓋這些檢查、失敗候選、迭代和最終二元求解。一般 3-SAT 的完整多項式判定依然未證明。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑 `outputs/ResidualContextualBinaryPivot.lean`、`outputs/ResidualContextualBinaryRun.lean`、`outputs/ResidualContextualBinaryNative.lean`、`outputs/ResidualContextualBinaryExamples.lean`。案例使用 Lean 核心化簡，七變數例另由 `TerminalCertificate.no_binary_representation` 核驗障壁。
