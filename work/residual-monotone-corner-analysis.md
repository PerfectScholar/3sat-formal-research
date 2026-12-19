# 里程碑 #249　正極性聯合邊界的精確有限判準

**研究問題**　#248 的四變數搜尋用了單邊拒絕與單一文字覆蓋。這些條件是否保留原精確投影問題？

- `localize_exact`。若所有外部文字為正，且目標是各組變數互不重疊的析取之合取，可刪去跨組子句。若第 $i$ 組沒有真文字，將該組和所有輔助位元以外的變數設為真。任何跨組子句都成立，因而原編碼的拒絕必能在保留的第 $i$ 組子句中找到。保留子句是原公式的一個子序列。
- `singleton_product_at_phase`、`localized_corner_criterion`。固定輔助賦值之後，各組只留下自己的條件。精確投影等價於兩項有限條件同時成立。每組在外部全假時對每個輔助賦值都拒絕；每組恰選一個真文字的任意組合，都至少有一個共同的輔助賦值使各組接受。正極性保證把更多外部變數從假改真時，已滿足的子句仍成立。
- `local_refuting_row`、`sideChoices_card_le_two`。每個輔助賦值與每組都有一條原始單邊子句，所有輔助文字在該賦值下為假，其餘文字包含同組所有可接受的單一選擇。各組至少四文字而原子句寬度至多三時，每條子句必提到輔助變數，故每組最多兩個單一選擇。
- `SignedExample.signed_rows_can_be_necessary`。含負外部文字時，精確 3-CNF 可用一對相反極性的跨組子句共同表達一側的析取。直接刪除跨組子句會丟失這個條件，Lean 已核驗一個反例。

固定表格下，刪除步驟逐條掃描。用顯式名單與二進位名稱相等比較時，若共有 $L$ 個文字出現、名稱長度至多 $b$，比較與篩選成本可取 $O(Lb\sum_i(1+|\mathrm{aux}|+|B_i|))$。此處已核驗語意與子句數界，這個計數是顯式名單實作的成本分析。有限考察的個數會隨輔助位元數與組數增長。

**證書重播**　四變數實驗產生 21,830 條 DIMACS 子句及 651,662 個 LRAT 動作。以 Lean 編譯執行的 `Std.Tactic.BVDecide.LRAT.check` 回傳 `true`。兩個輸入、重播程式與生成選項都已保留。Lean 核心已核驗有限語意判準的雙向等價。還須把有限條件的資料、編號與被檢查的 DIMACS 逐條接上，並在核心證明中引入證書的驗證結果，才能將四輔助變數下界登錄為定理。

```powershell
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/Replay.lean work/monotone-four-certificate/joint.cnf work/monotone-four-certificate/joint.lrat
python work/joint_auxiliary_monotone_experiment.py 4 --certificate-dir work/monotone-four-certificate-rebuilt
```

任意 3-SAT 的確定性最壞情況多項式位元時間仍待證明。Lean 模組可依帳本順序用 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑。
