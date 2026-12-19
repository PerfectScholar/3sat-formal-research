# 里程碑 #237　每組恰三且分量至多四點的獨立橫截集仍是 NP 困難

**研究問題**　#236 的補位會產生五點衝突分量。能否保留同樣的補位功能，並把每個衝突分量限制在四點？

| 補位構造 | 衝突圖的變化 | 核驗結果 |
| --- | --- | --- |
| #236 刪邊後再接補位點 | 一個四環先成為四點路徑，再接出第五點 | 補位點必定不能選，分量至多五點。 |
| #237 移出頂點後以孤立點替位 | 原四環的頂點 `0` 改名為 `12` 並放入待補的組。孤立點 `0` 填回原來的組。 | 補位點 `12` 必定不能選，衝突圖仍是三個四環與一個孤立點。 |

- `moved_rejects` 證明，如果選中 `12`，就能把它當成原反例中的 `0`，保留其他選中點，得到原反例的獨立橫截集。`moved_model` 核驗新增的四個組本身有解。`moved_padding_rejects_conflictingSingletons` 核驗兩組單選項互衝的反例在新補位後仍然無解。
- `padWith_exact` 與 `padWith_poly` 讓兩種補位共用正確性定理和多項式時間證書。每個缺位仍增加十三點、四組和十二條邊。原頂點及不同份補位構造之間沒有衝突邊，所以增加組數時，衝突分量不會合併。#236 的五點版本及其定理已重跑核驗。
- `reduceFour_shape` 對所有輸入核驗輸出每組恰三、每點至多兩個衝突鄰居、每個衝突分量至多四點。`reduceFour_poly` 與 `exactFourDecision_hard` 核驗從有界出現 3-SAT 的二進位多項式歸約及 NP 困難性。

依序使用 `work/check-research-lean.ps1` 檢查 `outputs/ResidualTransversalPaddingGadget.lean`、`outputs/ResidualTransversalPadding.lean`、`outputs/ResidualTransversalPaddingShape.lean`、`outputs/ResidualTransversalPaddingNative.lean`、`outputs/ResidualTransversalFourComponents.lean`。
