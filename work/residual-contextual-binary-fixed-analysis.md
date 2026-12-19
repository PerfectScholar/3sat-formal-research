# 二文字投影同時停住的 NP-hard 族

新版 #272 比對 #270 和 #271 的停止條件。#270 在每條子句都含三個不同變數時缺少二元見證。#271 可以處理這種寬度，卻在七變數的 `signCycle` 上因多數決反例而拒絕每個變數。本次將兩種停止條件放進同一個保留可滿足性的多項式歸約。

`reduction_spare` 證明，既有 `SupportBlindReduction.reduceThreeSAT` 的輸出對每個變數 \(v\) 都有一份局部賦值，使所有包含 \(v\) 的子句由其他文字滿足。這份賦值只需滿足該變數的相鄰子句，各變數的見證可以不同。證明分別核驗來源變數、出現位置的副本，以及固定值構造中的八個變數。

`attach` 為每個來源變數附上一份只在該點相交的 `signCycle`。每份有七條子句與六個新變數。給定來源模型，把每份七變數構造全設成相交點的值即可擴張模型。反方向限制在來源變數就得到原模型。`attach_exact` 核驗每個來源賦值的延伸等價，`attach_distinct` 核驗保留每條子句恰有三個不同變數，且不同子句不共享完全相同的變數集合。

`attached_majority_failure` 證明可把構造內的三個局部投影模型接到同一份來源局部賦值上。逐變數取多數值後，構造內兩種樞紐值都無法延伸回模型，因此外部的子句無法讓這個多數賦值變成投影模型。所有二文字公式的模型對這項運算封閉，故 `all_pivots_rejected` 證明每個候選都被 #271 拒絕。`residual_unknown` 核驗 #270 的來源投影分支與 #271 新增的分支都回傳未知。

`attach_length` 核驗附接增加的子句數恰為來源變數數的七倍，三文字來源的附接輸出至多為原子句數的 22 倍。`reduce_poly` 涵蓋原歸約、列舉變數、重新編號與輸出子句的固定多項式位元時間。`fixedSAT_hard` 證明同時停住的公式上的可滿足性仍為 NP-hard。`P_eq_NP_of_residual_decider` 將能判定這類公式的統一確定性多項式位元時間求解器接到原橋接定理，該求解器仍待構造。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑 `outputs/ResidualContextualBinaryLocal.lean`、`outputs/ResidualContextualBinarySource.lean`、`outputs/ResidualContextualBinaryPadding.lean`、`outputs/ResidualContextualBinaryPaddingBarrier.lean` 和 `outputs/ResidualContextualBinaryFixedHardness.lean`。
