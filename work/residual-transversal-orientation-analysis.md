# 里程碑 #240　從原始條款辨識選側，合併同側選項

**研究問題**　#238 能替三點分量的不同組配對。四環中的同側頂點也能同時使用，是否能在選側搜尋前，把它們對同一組的影響合併？

- `checked_of_squares`。兩次鄰接擴張即可看見整個四環。取分量在原分組頂點表中首先出現的頂點當代表，鄰接代表與否用來分側。同分量的不同側互相衝突，同側選項等價。證明也適用於兩側皆非空且互不重疊的完全二分分量。
- `quotient_exact`。先核對每對入組頂點的原衝突，恰好對應同代表、異側。把同側的重複選項縮成同一個文字，有孤立選項或同時包含相反兩側的組直接刪除。Lean 從原獨立橫截集構造選側賦值，也從改寫後每個滿足賦值構造原圖的橫截集。
- `solve_exact`、`solve_poly`。從原始二進位 CNF 解析分組與衝突，驗證選側關係並產生改寫後的條款。若每條至多兩個文字，就完整判定其可滿足性，否則回到既有入口。確定性多項式位元時間界包含解析、鄰接擴張、成對核對、改寫、未通過檢查的情況及 2-SAT。

| 案例 | 核驗結果 |
| --- | --- |
| `fourBlocks, threeSquares` | #238 的 Hall 入口拒絕。新入口將四個組各縮成一條二元條款，判定無解。 |
| `pairedPositive`，使用同一組衝突邊 | 合併同側選項並刪除一個恆真組，剩三條二元條款，判定有解。 |
| `coupledTernary`，仍使用同一組衝突邊 | 分量辨識通過，尚有同時涉及三個不同分量的組。新入口回傳未知。 |

重跑時用 `work/check-research-lean.ps1 -Source <模組路徑>` 依序檢查 `ResidualTransversalComponentHallNative`、`ResidualTransversalOrientation`、`ResidualTransversalOrientationShape`、`ResidualTransversalOrientationNative`。一般三元選側約束仍缺統一確定性多項式求解界。
