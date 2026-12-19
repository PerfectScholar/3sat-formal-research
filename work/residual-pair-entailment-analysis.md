# 第 123 筆里程碑：同一批三元見證下的等值判定

給定來源 3-SAT 與見證數 (n)，構造一個可滿足的 CNF，指定共用變數 0 與 1。所有子句均有三個相異變數，支撐集合也彼此相異。恰有 (n) 個第三變數為指定變數對提供相同的符號差，且這一整組觀測與來源公式無關。

| Lean 定理 | 核驗範圍 |
| --- | --- |
| `reduce_phase` | 兩個相同取值都能延伸。兩個相反取值各自都在來源 3-SAT 可滿足時且僅此時能延伸。 |
| `pair_witness_iff`、`counter_tails_low` | 指定變數對的見證恰為給定的 (n) 個第三變數。任何相反取值的模型都把這些第三變數設為假。 |
| `image_length`、`reduce_poly`、`growing_poly` | 對正規化後的 (m) 條來源子句，構造恰有 (19+3n+2m) 條子句。原生確定性多帶圖靈機有多項式時間界。見證數可固定，也可取為輸入子句數加二。 |
| `counter_complete`、`equality_complete` | 在上述承諾類別中，是否存在相反取值的模型是 NP-complete，兩個變數是否在所有模型中相等是 coNP-complete。 |

兩個測試來源只差一個文字符號。它們各產生 71 條三元子句，指定變數對的 8 個見證完全相同。Lean 核驗第一個輸出只允許相同取值，第二個輸出也允許兩個相反取值。這一輪界定了完整辨識語義等值的難度。

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 依序重跑 `ResidualPairEntailment`、`ResidualPairEntailmentShape`、`ResidualPairEntailmentNative`、`ResidualPairEntailmentComplexity`、`ResidualPairEntailmentFixtures`。Lean 4.36.0-rc2 核驗九項執行檢查及一個等值定理。

下一個待驗證問題是，哪些有結構的矛盾證書可以用多項式時間找出並驗證。可先固定兩種反向取值，測試殘式是否落入具可核驗 refutation 的 Horn 子類。這些等值關係可以接到已驗證的奇偶傳播，再檢查縮減後的殘式。
