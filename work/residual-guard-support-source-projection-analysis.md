# 將覆蓋折疊轉回 CNF 的變數投影

新版 #270 問的是 #269 找到的折疊能否直接用於來源公式。把每個變數的正負文字配對加入覆蓋問題後，任何可折疊中心 \(v\) 的兩個鄰居必有一個是 \(\neg v\)，另一個是不同變數的文字 \(w\)。來源中必有子句 \(v\lor w\)，而且每條含 \(v\) 的來源子句都含 \(\neg v\) 或 \(w\)。Lean 的 `recover_safe` 和 `safe_prepared` 分別證明折疊可轉成這條來源規則，以及符合來源規則的變數也能建立原折疊見證。`tight_budget_projection` 證明舊覆蓋判定在每個變數恰配一個文字的預算下，等價於投影後的可滿足性。

投影刪除含 \(v\) 的子句，再把其餘子句中的 \(\neg v\) 替換為 \(w\)。`project_extension` 證明每一個外部賦值滿足投影，當且僅當只改動被消去變數的值就能滿足原式。從原模型取得投影時，若 \(\neg v\) 使某子句為真，則見證子句迫使 \(w\) 也為真。反方向可令 \(v\) 的真值為 \(w\) 的反值，保留每條原子句的滿足性。這個定理允許其他子句有任意寬度。

每次成功投影至少刪除見證子句，移除一個變數，不增加子句寬度或引入新變數。迭代至多使用原子句數的輪次。接著移除恆真子句和子句內的重複文字。剩餘子句全為二文字以下時，交給既有二元求解器。`probeThree_exact` 核驗回傳布林答案時的正確性。`probeThree_poly` 核驗整個入口的固定確定性多項式位元時間，涵蓋原入口、建立虛擬配對、候選辨識與核驗、重複投影、清理和二元求解；`rounds_storage` 核驗迴圈狀態的二次編碼上界。

| 輸入 | #269 入口 | 原式直接交給二元入口 | #270 入口 |
| --- | --- | --- | --- |
| `fourSigns` | 未知 | 不可滿足 | 不可滿足 |
| `ternaryReject` | 未知 | 未知 | 投影後不可滿足 |
| `ternaryAccept` | 未知 | 未知 | 投影後可滿足 |
| `eightSigns` | 未知 | | 未知，另有不可滿足證明 |

`distinct_fixed` 證明每條子句恰有三個不同變數的公式都維持原狀。這類公式沒有來源規則需要的二元見證。`distinct_attempt_unknown` 核驗新的來源分支對這類非空公式回傳未知。既有的 `SupportBlindReduction.reduceThreeSAT` 把一般 3-SAT 歸約到這個形狀，因此 `fixedThree_hard` 證明投影固定點上的 3-SAT 語言仍為 NP-hard。`eightSigns` 涵蓋三個變數的全部符號組合，Lean 證明它不可滿足，而合併後的入口仍回傳未知。尚無適用於所有輸入的多項式位元時間判定定理。

以 `work/check-research-lean.ps1 -Source <模組路徑>` 依序重跑 `outputs/ResidualGuardSupportFoldingNative.lean`、`outputs/ResidualGuardSupportFoldingExamples.lean`、`outputs/ResidualGuardSupportSourceProjection.lean`、`outputs/ResidualGuardSupportSourceRun.lean`、`outputs/ResidualGuardSupportSourceNative.lean` 和 `outputs/ResidualGuardSupportSourceExamples.lean`。具體案例用 Lean 核心化簡核驗。
