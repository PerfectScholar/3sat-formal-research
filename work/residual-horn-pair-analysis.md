# 第 124 筆里程碑　批次合併由反例矛盾證得的變數關係

對每對出現的變數試相等及互補兩種關係。固定一種關係後，檢查違反它的兩個取值組合。兩個殘式都能由單位傳播推出空子句時，才把該關係加入符號圖。再沿路徑傳播符號，每個連通分量使用同一個代表變數。

| Lean 定理 | 核驗範圍 |
| --- | --- |
| `horn_scan_iff`、`horn_subproof` | Horn 公式無解恰可由完整單位傳播驗證。若 Horn 子公式本身無解，原公式也可由同一個深度零檢查駁斥。 |
| `detects_horn_complete`、`evidence_models` | 兩個反例殘式都是 Horn 時，完整辨識該對的真實關係。對任意 CNF，成功辨識的邊均為所有模型的邏輯後果。 |
| `reachable_representative`、`quotient_sat`、`quotient_strict` | 一條連通路徑可讓整組變數共用代表。合併保留可滿足性與原來的寬度上界，每個模型均可用符號偏移還原。至少找到一條邊時，出現的變數數量嚴格下降。 |
| `quotient_poly` | 完整一輪的候選掃描、兩次單位傳播、找代表和改寫均納入二進位編碼下的確定性多項式最壞時間界。 |
| `hard_pair_missed` | 第 123 筆構造的指定變數對，在兩個違反等值的取值下都只留下寬度至少二的子句。深度零檢查無法從該對提取等值。 |

純三元測試的一條鏈包含等值和互補。直接檢查漏掉鏈兩端的關係，圖上的傳播把三個變數合併成一個代表。一次改寫把 17 條子句、17 個出現的變數減到 5 條、15 個。在同一案例中，上一輪的局部符號觀測會提出相反方向的關係。測試量到的是殘式大小，尚未量測計算時間的節省。

依序用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 核驗 `ResidualHornPairEvidence`、`ResidualHornPairQuotient`、`ResidualHornPairNative`、`ResidualHornPairBarrier`、`ResidualHornPairFixtures`。工作區的 Lean 4.36.0-rc2 也已建置 `CslibFrontier.Computability.Complexity.Problems.HornSAT`。最後一個模組包含十項執行檢查。

下一個待驗證問題是反覆合併是否能穩定暴露新的關係。先利用出現變數只減不增的事實，為每輪編碼長度和累計時間建立同一個界，再檢查新的固定點。
