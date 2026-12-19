# 第 121 筆里程碑：沿部分接合路徑傳播極性

將每項相對符號記成 (x_u oplus x_v=b)，每個變數在圖中各有真、假兩個狀態。從固定極性的變數開始傳播，至多掃過狀態清單長度那麼多輪，就會得到全部可達狀態。若奇偶環能從某個狀態回到同一變數的相反狀態，該組比較無解，即使環上沒有固定極性也能發現。

| Lean 定理 | 核驗範圍 |
| --- | --- |
| `closure_exact` | 在有限狀態圖上，傳播得到的狀態恰好是從初始狀態可達的狀態。 |
| `identifiable_iff` | 比較有解時，一個變數的值在所有解中相同，當且僅當它從某個固定極性可達。沒有固定極性的連通分量可以整組翻轉。 |
| `selfConflict_no_model` | 由閉路導出的自我翻轉排除該組比較的任何解。 |
| `discover_sound`、`prepare_fixed` | 從原 CNF 的二元子句提出比較，用出現的文字做起點。只接受滿足每個受影響原子句的提案。每次成功嚴格減少子句數，重複執行後，到達沒有可接受提案的固定點。 |
| `prepare_poly` | 組成比較、試起點、傳播、驗證及重複刪除，在二進位名稱編碼下合計有確定性多項式最壞時間界。 |
| `no_binary_barrier` | 若每個候選文字都有一個包含其反向文字而缺少它的子句，且公式沒有二元子句，則此程序不會刪除子句。 |
| `dense_fixed`、`P_eq_NP_of_fixed_solver` | 第 118 筆的密集構造是此規則的固定點。從任意 3-SAT 到這類固定點的原生多項式化簡仍成立。 |

案例有三條二元接合子句和四條跨接的三元子句。單輪傳播到不了末端，完整傳播能找到末端的極性。兩種一致賦值掃描都停在原式，密集構造的上一版辨識也找不到合適的共同變數。新的程序從原 CNF 自行提出並驗證賦值，將 8 條子句降為保留的 1 條。另一案例的二元子句可同時滿足，提出的相對符號卻有矛盾環，程式只拒絕刪除提案。測試量到的是刪除子句數，未估計一般 3-SAT 的剩餘決策時間。

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 依序重跑 `ResidualParityReach`、`ResidualParityOrientation`、`ResidualParityDeletion`、`ResidualParityReachNative`、`ResidualParityDeletionNative`、`ResidualParityDiscovery`、`ResidualParityDiscoveryNative`、`ResidualParityBarrier`、`ResidualParityDiscoveryFixtures`。Lean 4.36.0-rc2 核驗十二項執行檢查。列印的定理依賴 `propext`、`Classical.choice`、`Quot.sound`。

固定點結果顯示下一關在提案的來源。第 120 筆的密集構造專用還原程序仍可處理該化簡的輸出。下一個待驗證問題是能否直接從三元子句的重疊提取相對符號，並計入試錯、矛盾檢查與刪除驗證的成本。
