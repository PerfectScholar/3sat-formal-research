# 第 119 筆里程碑：從子句還原密集構造的來源

給定二進位名稱編碼的 CNF，`recover` 從輸入找出與每一對其他變數都有共同子句的候選變數。含候選變數的全負子句提供圖邊。對第 118 筆的密集構造，這些邊恰好形成各自獨立的星形圖。兩個非候選變數同組，當且僅當其名稱相同、兩者相鄰或兩者有共同鄰居。保留避開候選變數且組內無相異變數的子句。

| Lean 定理 | 核驗範圍 |
| --- | --- |
| `locate_image`、`sameBlock_image`、`center_image` | 來源有至少兩個出現的變數時，唯一找回共同變數。在密集構造上，圖邊判定找回分組與中心。 |
| `recover_image` | 對上述構造的任意單射改名及任意子句、文字重排，回傳的子句族等於改名後的來源。等價依有符號文字集合比對，可忽略重複。 |
| `recover_sound` | 接受任意 CNF。成功回傳時，每個刪除的子句已有一個由固定賦值滿足的文字，其變數不出現在保留子句中。保留部分的模型可用這個賦值延伸，可滿足性相同。 |
| `recover_poly` | 共同變數辨識、分組查詢、子句篩選和最後檢查，整體皆納入原生確定性多帶圖靈機的多項式最壞時間界。 |

可執行測試把 19 個變數全部改名，反轉 184 條子句和每條子句的文字順序，實際還原一條三變數子句。另測試任意輸入上可支付和不可支付的刪除各一次。一次辨識可移除整批接合子句，本例實測刪除 183 條。來源可滿足性仍待求解，這次沒有量測決策搜尋時間的節省。

依序用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 重跑 `ResidualDenseRecovery`、`ResidualDenseRecoveryHub`、`ResidualDenseRecoveryBlocks`、`ResidualDenseRecoveryExact`、`ResidualDenseRecoveryNative`、`ResidualDenseRecoveryFixtures`。Lean 4.36.0-rc2 核驗四項執行檢查及重排案例的定理。列印的定理只依賴 `propext`、`Classical.choice`、`Quot.sound`。

下一個待驗證問題是各變數可獨立翻轉極性時能否仍還原。翻轉可能消除全負子句，可測試同一共同變數在不同接合子句中的相對符號，是否足以找回分組及驗證用賦值。
