# 第 127 筆里程碑　一次額外決策的探測範圍

單位傳播停住且沒有空子句時，一次額外決策若要靠單位傳播駁倒兩個分支，兩邊都要先產生單位子句。對文字不重複的子句，每一邊都恰需一條含對應反向文字、在該取值下未被滿足的二元子句。`split_creates_unit_iff` 證明此等價。`scanOne_eq` 證明只分支在符合條件的變數上，和窮舉所有變數結果相同。`scanOne_poly`、`evidenceOne_poly` 核驗縮減候選後的原生多項式實作。`evidenceAt_poly` 對每個固定深度分別成立。

在線性三元輸入中，提供正反兩種二元條件的原子句來自不同的已固定變數。因此一次決策若能駁倒某個雙變數取值，最初固定的兩個變數必須共現，或各自和同一個變數共現。`depth_one_pair_nearby` 與 `nearby_filter_preserves_evidence` 證明可用這個條件先篩掉變數對。

- 16 子句的線性公式利用兩個六變數蘊含環。深度一辨識出深度零漏掉的等值。兩個反例階段的分支候選各從 12 個縮到 6 個。等值的兩種取值都能延伸成模型。
- 兩個構造共用一個端點後，兩條被辨識的等值可推出端到端等值。端點之間沒有長度一或二的共現路徑，直接深度一探測仍會漏掉。第 126 筆的另一個等值也仍未辨識，其中一個反例階段連第一個分支候選都沒有。

這次量測涵蓋候選數，尚無執行時間比較。下一步是從共現鄰接表直接列舉距離至多二的變數對，將局部證據接到可跨越較遠變數的等值合併，並驗證列舉及整體收束成本。

以 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 依序重跑 `ResidualHornPairEvidence`、`ResidualProbeNative`、`ResidualHornPairNative`、`ResidualHornPairLinearBarrier`、`ResidualHornPairDepthOne`、`ResidualHornPairNearby`、`ResidualHornPairDepthOneNative`、`ResidualHornPairDepthOneFixtures`。最後一個模組包含六項執行檢查。
