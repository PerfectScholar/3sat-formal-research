# 第 122 筆里程碑：從三元子句的重疊提出相對符號

真正的三元子句可為其中一對變數提出相對符號。程序要求同一對變數在兩條子句中有相同符號差，且兩條子句的第三變數相異。若任何同對觀測給出相反的符號差，該對就不提供邊。由這些邊傳播得到的部分賦值，必須通過原 CNF 上每條受影響子句的檢查，才能刪除。

| Lean 定理 | 核驗範圍 |
| --- | --- |
| `edge_iff`、`evidence_reorder` | 辨識條件等價於兩個不同的第三變數和全體同對觀測一致。子句及文字順序、重複子句不改變邊集合。 |
| `discover_sound`、`discover_poly` | 偵測、收集符號、傳播、所有失敗嘗試和刪除驗證合計有原生確定性多項式最壞時間界。每次成功都嚴格減少子句數並保留可滿足性。 |
| `parallel_has_witness`、`parallel_agreed`、`parallel_extends` | 見證可以任意多且全部一致，同時兩個共用變數的四種取值仍都能延伸成模型。 |
| `dense_hub_edge`、`dense_fixed`、`P_eq_NP_of_fixed_solver` | 密集構造的重疊確實產生大量邊，但共同變數與各變數的等值邊使傳播要求一致賦值。兩種一致賦值都被反號子句擋住。任意 3-SAT 仍可在原生多項式時間內縮減至本規則與上一輪二元規則的共同固定點。 |

全由真正三元子句組成且支撐相異的測試，從 26 條刪至保留的 4 條。上一輪二元規則與兩種一致賦值掃描都無法縮減該例。重複相同第三變數的案例產生零條邊，另一個案例驗證一項反向觀測可否決兩項相符觀測。在可滿足的三角形案例中，各條邊都有一致的局部見證，但三條邊合起來產生矛盾。這次量到的是子句的縮減，未量測剩餘 3-SAT 的求解時間。

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 重跑 `ResidualParityDiscoveryNative`、`ResidualTernaryPairEvidence`、`ResidualTernaryPairNative`、`ResidualTernaryPairLimits`、`ResidualTernaryPairBarrier`、`ResidualTernaryPairFixtures`。第一個模組重用既有的起點掃描與提案機器。Lean 4.36.0-rc2 核驗十項執行檢查。列印的定理只依賴標準公理。

下一個待驗證問題是，在任意多的同對見證已給定時，其他子句對第三變數的約束是否足以讓相對符號成為邏輯後果。可將「兩種反向取值能否延伸」化為明確的查詢，再檢查該查詢的原生複雜度。
