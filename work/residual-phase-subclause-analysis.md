# 用兩個分支的二文字後果縮短四文字子句

新版 #275 延續 #274。之前須在投影公式中找到一條已存在的短子句，才能用涵蓋關係刪除四文字子句。這次改為檢查該四文字子句是否含有一個三文字以下子句，能由兩個限制分支各自推出。分支包含與被消去變數無關的共同二文字子句。

`entailment_has_binary_subclause` 證明，二文字公式若蘊含一條子句，就蘊含其中某個二文字以下的子句。若每個至多二文字的子句都有反模型，對三個各省去不同文字的反模型取逐變數多數，可以得到更長子句的反模型。這個歸納利用二文字公式的模型對多數運算封閉。`shared_subclause` 因此把共同縮短條件等價成兩張表各提供一個後果，且兩個後果的聯集仍在原子句內並至多有三個文字。

實作先沿用 #274 的句法清理，再從仍過寬的子句收集文字。設共有 \(L\) 個不同文字，每次評估一個候選時，兩個分支總共測試 \(2(1+L+L^2)\) 條二文字以下的候選後果。每條四文字子句至多試刪四個文字，此處只重用後果表並檢查涵蓋。`accepts_iff_common_subclauses` 核驗此辨識器完整辨識每個剩餘四文字子句是否有兩分支共同推出的短子句。`candidate_exact` 和 `rounds_exact` 核驗投影及疊代保留每個外部賦值的延伸條件。`probeThree_poly` 核驗固定確定性多項式位元時間，涵蓋表的建立、查找、失敗候選、全部投影及最後判定。

在具體背景例中，舊投影留下兩條四文字子句。第一個分支推出 \(x_1\lor x_2\)，第二個分支推出 \(x_3\)。兩條後果合起來得到共同的三文字子句，取代兩條四文字子句。另一份七子句的純三文字公式在 #274 回傳未知，而新入口判定可滿足。#274 翻轉符號的七變數反例仍沒有可用的投影，整合入口仍回傳未知。一般 3-SAT 的多項式時間判定仍未證明。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑 `outputs/ResidualBinarySubclause.lean`、`outputs/ResidualPhaseSubclause.lean`、`outputs/ResidualPhaseSubclausePivot.lean`、`outputs/ResidualPhaseSubclauseRun.lean`、`outputs/ResidualPhaseSubclauseNative.lean`、`outputs/ResidualPhaseSubclauseCriterion.lean` 和 `outputs/ResidualPhaseSubclauseExamples.lean`。
