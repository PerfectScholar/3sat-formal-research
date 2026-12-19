# 里程碑 #235　把局部消元停滯改寫成衝突圖的獨立橫截集

**研究問題**　#234 的共用守衛程序仍無法判定 `capEscape`。把同類公式改寫成每組選點、選點彼此不能衝突後，哪些條件足以直接判定，哪些結構限制仍留下全域困難？

- `formula_sat` 證明，將選點解讀為把該變數設為假時，負子句要求每組至少選一點，正二文字子句禁止同時選中兩端。`decode_exact` 從原 CNF 查核並擷取這兩種子句，保留可滿足性。
- `two_blocks_degree` 證明兩組時，第一組非空、第二組至少三個不同選項，而且每點至多兩個衝突鄰居且無自環，就一定能選到相容的一對。`tryTwo_poly` 與 `solve_poly` 證明實際程序的二進位多項式時間界，涵蓋輸入辨識、組與邊的建立、對兩組候選和衝突邊的掃描，以及必要時執行既有部分求解器。兩組各三個選項時至多檢查九對。`capEscape_decided` 核驗原始八子句入口直接回傳可滿足，舊入口在此例回傳未知。
- 從有界出現的 3-SAT 歸約時，每次文字出現都有一個獨立頂點，每條來源子句形成一組，同名反號的出現之間才加邊。`encode_exact` 證明橫截集與來源公式可滿足等價。`reduce_shape` 證明所有歸約輸出都由一到三個選項的不相交分組組成，每個選項最多兩個衝突鄰居，每個衝突連通分量最多三個頂點。`decision_hard` 證明整個判定問題仍是 NP 困難。成本以原始 CNF 的二進位長度計，頂點使用由輸入位置得到的一元索引。小分量各自的選擇會被同一條來源子句形成的組耦合。

| 案例 | 選項組與衝突圖 | 形式化結果 |
| --- | --- | --- |
| `capEscape` | 兩個三選項組，衝突圖是一個六環 | `capEscape_decided` 核驗新原始 CNF 入口判定可滿足。 |
| `threeSquares` | 四個三選項組，衝突圖是三個互不相交的四環 | `threeSquares_bounded` 與 `threeSquares_noTransversal` 核驗度至多二且無解。 |

三個四環的構造有既有文獻。這裡的具體分組和無解推導在 Lean 中核驗。上述 NP 困難歸約允許一到三個選項的組，三選項反例單獨證明每組恰三也可能無解。 [Haxell 與 Wdowinski，Constructing graphs with no independent transversals](https://arxiv.org/html/2309.12150)

依序使用 `work/check-research-lean.ps1` 檢查 `outputs/ResidualConflictTransversal.lean`、`outputs/ResidualConflictTransversalNative.lean`、`outputs/ResidualConflictTransversalCases.lean`、`outputs/ResidualConflictTransversalInput.lean`。
