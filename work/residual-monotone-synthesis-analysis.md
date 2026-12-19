# 里程碑 #250　從精確編碼到 LRAT 所檢查的公式

**研究問題**　#249 的有限判準能否逐條接到四變數搜尋的實際 CNF，使任何符合前提的原始編碼都導出這個 CNF 的模型？

- `rows_iff`、`refuting_candidate`。以單邊外部變數和輔助變數的索引列舉候選子句。對每組及每個輔助賦值，#249 找到的反駁子句可去掉重複文字，再依序換成索引。固定輔助賦值決定出現的輔助文字極性。Lean 核驗所得候選在列舉內，並保留原反駁子句的文字。
- `table_of_source`。用每組六個外部變數的雙射及輔助變數的雙射建立選擇表。挑一個能接受首對文字的賦值作為零相位，其他相位用逐位異或換座標。這保留所有輔助賦值，也使固定首對文字的兩條單位子句成立。覆蓋、每側最多兩個選擇、候選啟用限制和每側拒絕，都有對應定理。
- `checker_sat_of_source`。選擇表給出 Lean 生成公式的模型。依首次出現的枚舉順序編號，並轉成 LRAT 所使用的 `Std.Sat.CNF`，仍保留模型。這項結果適用於任意變數名稱和任意固定的輔助變數數量。
- `five_aux_of_lrat_check`。若四變數公式的 LRAT 檢查結果為真，Lean 已核驗兩組互不重疊的六文字析取在外部正極性的精確 3-CNF 編碼中至少需五個輔助變數。證明用 #247 的四變數下界排除更少的情形。

**執行重播**　`Compare.lean` 生成 1,456 個變數、21,830 條子句的 DIMACS。統一換行後，與既有證書的輸入在變數編號、子句內容和順序上完全相同。它再直接對生成的 `Std.Sat.CNF` 執行原 LRAT 的 651,662 個動作，回傳 `true`。Lean 核心核驗了從原始編碼到檢查公式的推導與條件下界。剩餘工作是把這次 LRAT 檢查的結果引入核心核驗的閉合證明。任意極性的編碼與任意 3-SAT 的確定性多項式位元時間仍是開放的研究缺口。

依帳本順序以 `work/check-research-lean.ps1 -Source <模組路徑>` 編譯。執行重播使用同一組 `LEAN_PATH` 和以下命令。

```powershell
$repo = Join-Path (Get-Location) 'work/complexitylib'
$packages = Get-ChildItem -LiteralPath (Join-Path $repo '.lake/packages') -Directory |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@((Join-Path $repo '.lake/build/lib/lean'),
  (Join-Path (Get-Location) 'work/lean436-artifacts')) + @($packages)) -join ';'
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/Compare.lean work/monotone-four-certificate/joint.cnf work/monotone-four-certificate/joint.lrat
```
