# 整合入口的共同停止條件與附加構造的消去

新版 #273 沿用 #272 的歸約，檢查 #271 整合入口中更早的覆蓋前處理。若選取的來源子句含三個不同變數，與它相交的三組人工正負配對都要命中。兩個代表無法命中三個不同變數的配對。因此 `small_picks_are_guards` 證明，在最多兩個代表時，只能選人工配對。`small_batch_autarkic` 和 `small_batch_distinct_names` 證明，這些代表給各變數一致的局部賦值，且每條與選取變數相接的來源子句都由選取的文字滿足。

把該局部賦值限制到任何涉及的七變數構造，得到同樣條件。`small_autarky_impossible` 用 Lean 核驗，其中沒有只選一個或兩個不同變數的非空局部賦值。這使打包停住，而來源子句全為三文字，折疊也無二元見證。結合 #272 對兩個投影分支的停止證明，`reduce_combined_stops` 核驗歸約的每份輸出在 #271 的整合入口都回傳未知。`unresolvedSAT_hard` 證明此未判定族的可滿足性仍為 NP-hard，沿用 #272 已核驗的多項式位元時間歸約。

在單個七變數構造內，將位置 1、2、5 設為假，可以同時滿足它們接觸的六條子句，只留下位置 3、4、6 的一條。這個三變數見證與一、二變數的拒絕都用 Lean 核心核驗。進一步，每條附加子句都含至少一個私有負文字。既有的 `UniformAutarky.step` 取最大的全假局部賦值，無需逐組枚舉三元組。`uniform_false_commutes` 證明，在附接後做一次這個消去，恰等於先在來源做同一次消去，再重新編號。因此全部附加子句都會消失，來源子句也依原本的全假規則處理。底層程序的固定多項式位元時間界涵蓋候選辨識和子句刪除。

此結果把障壁定位到 #271 的整合入口，也核驗既有的全假消去能移除該障壁的附加構造。任意 3-SAT 的固定多項式位元時間判定仍未證明。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑 `outputs/ResidualContextualBinaryPacking.lean`、`outputs/ResidualContextualBinaryCombinedBarrier.lean` 與 `outputs/ResidualContextualBinaryPackingRecovery.lean`。
