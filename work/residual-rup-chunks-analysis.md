# 里程碑 #251　以 Lean 核心分段核驗 RUP 證書

**研究問題**　#250 的 LRAT 結果可否拆為局部計算，由 Lean 核心逐段核驗？

- `KernelRup.sound`。檢查器先假定目標子句的所有文字為假，再依序讀取提示子句。只有一個未被否決的文字時，該文字必須為真。若某條提示子句的所有文字都被否決，就導出矛盾。Lean 核驗這個純串列判準的健全性。
- `checkChunk_congr`、`checkChunk_sound_on_imports`。一段的核驗只需本段結論和實際引用的子句。兩份資料庫若在這些索引上的子句相同，核驗結果相同。對較早的引用有滿足性前提時，本段所有結論都成立。
- `checkChunks_flatten`、`unsat_of_checked_chunks`。各段的局部真值可以合成一個核驗結果。當原始子句已與資料庫對齊、所有必要區塊均通過核驗，且其中一個結論為空子句時，原公式不可滿足。
- `RupTail.checkedChunks`、`RupTail.refutes_imports`。截至原 LRAT 首次推出空子句的最後 256 個推導，拆為 8 段並以 `decide +kernel` 核驗。引用表包含 844 條早於這 256 步的子句，共讀取 3,366 次提示。若這些匯入子句成立，末段的空子句給出矛盾。獨立的 `CompareTail.lean` 用標準 LRAT 解析器確認所用的子句與提示順序。

**成本比較**　實測內建檢查器的雜湊表路徑會卡在核心化簡；局部純串列檢查可完成閉合計算。以二元樹保存區塊的子句，每次查找只走一條路徑。若一個推導的目標含 $t$ 個文字、第 $i$ 條提示含 $s_i$ 個文字，串列查找與去重的比較數可由 $\sum_i O(s_i(t+i+s_i))$ 估計。另計子句索引查找、區塊取材與跨區塊資料對齊成本。這是實作成本分析，證明核驗的結論是健全性與可組合性。

**證書觀測**　從首次空子句逆向追蹤，481,919 次子句新增中有 346,673 次保留，涉及 15,636 條原始子句。對保留步驟追蹤單元傳播的原因，提示數在切片前後均為 25,731,902。這是對本證書的重跑觀測。

仍需從原公式核驗尾段的早期匯入，再把必要證明組成一份閉合的核心證明。任意 3-SAT 的確定性最壞情況多項式位元時間仍待證明。

```powershell
python work/monotone-four-certificate/extract_rup_tail.py outputs/ResidualMonotoneRupTail.lean --length 256 --chunk-size 32
python work/monotone-four-certificate/extract_rup_tail.py --measure-dependencies
```

依帳本順序以 `work/check-research-lean.ps1 -Source <模組路徑>` 編譯。獨立比對使用與 #250 相同的 `LEAN_PATH`，執行以下命令。

```powershell
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/CompareTail.lean work/monotone-four-certificate/joint.lrat
```
