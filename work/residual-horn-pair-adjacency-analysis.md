# 第 128 筆里程碑　共現列舉與深度一合併

從每條子句產生共現邊，再為各變數列出一至兩步可達的端點。線性三元公式上，這個候選清單保留所有一次決策可證得的符號等值。`nearbyEvidence_iff` 比較的是證據成員，允許列舉順序有別。若每個共現鄰接清單含自身至多有 $D$ 個名稱，而公式有 $n$ 個出現的變數，符號候選數至多為 $2n(D+D^2)$。`nearbyPairs_poly` 核驗二進位輸入下的原生多項式時間。

每輪先做共現探測。有證據便合併其連通分量，共現掃描沒有證據時再掃所有變數對。這個回退也涵蓋合併後失去線性的公式。`runOne_sat`、`runOne_threeSAT_iff` 保證語意和三元寬度。`runOne_exhausted` 保證輸出已找不到任何深度一證據。`runOne_poly` 將去重、回退與所有合併輪次納入統一確定性多項式時間界。

- 兩個相接的六變數蘊含環構造共 32 條子句。第一輪從 702 個符號候選篩到 652 個。兩條局部等值讓距離超過二的兩端選到同一代表，變數數量從 27 降至 25。
- 四個互不相交的構造將首輪候選從 3,080 個篩到 728 個。這是候選清單的量測，整體時間尚未量測。
- 第 126 筆的 80 子句可滿足公式在新流程中仍原樣輸出，保留了未被深度一探測辨識的等值。

重跑時先建置 `ResidualHornPairQuotient`、`ResidualHornPairSaturation`、`ResidualHornPairNative`、`ResidualHornPairSaturationNative`，再執行 `ResidualHornPairAdjacency`、`ResidualHornPairAdjacencyNative`、`ResidualHornPairDepthOneSaturation`、`ResidualHornPairDepthOneFixtures`。每個模組用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 核驗，最後一個模組含十一項執行檢查。

下個命題擬利用既有的小集合擴張與局部配色定理，分析失敗是否延伸到任意固定探測深度。一般 3-SAT 的統一多項式最壞時間求解仍待證明。
