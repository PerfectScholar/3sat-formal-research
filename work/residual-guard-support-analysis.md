# 多條單位傳播鏈的初始事實集合

里程碑 #266 把 #265 的固定順序推導換成一個可用多條推導的判定問題。固定一張分組表，每組至少要有一個被選中的外部訊號。任何被選的訊號都能用二文字條款觸發本組的內部訊號。三文字條款把前一組的累積訊號和本組訊號合併。開頭的累積訊號由一條正單位條款設定，末端有一條負單位條款。

`forcesConflict_iff_covers` 證明，將已選訊號設為真之後，公式無延伸恰好等價於每組都有被選訊號。有未覆蓋組時，將各組的內部訊號設成該組是否被覆蓋，並將每個累積訊號設成其前綴是否全被覆蓋，可以直接構造模型。全部覆蓋時，`unitConflict_exact` 證明可用單位傳播推出末端的兩種符號。對 (m) 組和 (L) 次訊號出現，網路恰有 (2+m+L) 條子句，且每條是寬度至多三的 Horn 子句。

對互不重疊的 (n) 個二選一組，最小初始集合恰含 (n) 個訊號。每組各選一個得到 (2^n) 個不同的極小集合。`disjoint_network_explicit_family_lower` 證明，任何用「包含表內至少一個固定集合」精確判定矛盾的表都需要至少 (2^n) 項。每個極小集合只能由自己見證。這族公式只有 (3n+2) 條子句。分組表示可直接掃描。在給定候選清單長度 (k) 時，`scan` 最多做 (Lk) 次訊號相等比較，`scan_poly` 把比較的二進位成本也算進去。

對可重疊的組，`prepareThree` 為 3-SAT 的每個出現變數建立兩個獨立的外部訊號，分別代表其兩種值。每變數加入一個二選一組，每條原子句加入一個組。預算設定為相異變數數。每變數的組迫使至少選一個訊號，預算再迫使至多選一個，原條款組因此恰好檢查該賦值。只含正負相反兩個單位子句的來源是具體對照。預算一時不存在可觸發矛盾的初始集合，預算二時可同時選兩個獨立訊號。`prepareThree_poly` 與 `networkInput_poly` 已計入辨識寬度、找出相異二進位名稱、建立標記、產生私有索引以及輸出全部子句的成本。私有索引使用一元編碼，索引上限由組數界定。

`hornSparseConflict_hard` 因此證明，即使原始輸入是這種小型 Horn 3-CNF，問是否存在預算內的初始集合仍是 NP 困難。`P_eq_NP_of_fast_sparse_conflict` 給出到目前任意 3-SAT 橋接的條件式推論。表大小下界限於顯式的固定集合清單。快速驗證已給定的集合與搜尋預算內集合是不同問題。任意 3-SAT 的統一確定性多項式時間求解器仍待證明。

依序用 `work/check-research-lean.ps1 -Source <模組路徑>` 核驗 `outputs/ResidualGuardSupport.lean`、`outputs/ResidualGuardSupportNetwork.lean`、`outputs/ResidualGuardSupportNative.lean`、`outputs/ResidualGuardSupportPropagation.lean` 和 `outputs/ResidualGuardSupportNetworkNative.lean`。
