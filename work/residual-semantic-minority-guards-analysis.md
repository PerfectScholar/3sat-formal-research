# 里程碑 #234　依守衛語義合併變數

**研究問題**　#233 只比對同一條有序尾子句。若同一約束由不同數量或寫法的尾子句表達，能否在展開前辨識、合併並刪除重複守衛？

- 對每個指定方向收集所有反向出現的子句，移除該變數後取剩餘子句的合取。這個守衛公式刻畫何時可以把該變數設成指定方向。當一對變數的守衛都只讀群組外名稱，而且對每份外部賦值等價，`alias_exact` 證明合併並刪掉其中一側的反向子句會保留群組外賦值的可延伸性。`equal_iff_uniform` 證明，在容許兩側分別有正單元需求的模型中，守衛等價正是共用訊號對所有需求都精確的條件。
- 對三文字輸入，移除一個已出現的名稱後，守衛子句至多剩兩個文字。雙向逐子句測蘊涵時，在來源守衛加上使目標子句為假的單元條件，使用已驗證的 2-SAT 程序檢查反例。`admissible_iff_of_width3` 與 `pick_none_iff` 刻畫辨識器對具反向出現、守衛不交叉的變數對何時可以做一步。
- 每次接受都嚴格減少子句，不增加寬度，也不引入新名稱。`finish_fixed` 按起始子句數迭代到固定點。`solve_poly` 涵蓋候選列舉、守衛擷取、雙向查核、實際替換與去重、迭代及後續求解。新分支回傳未知時會執行 #233 的部分求解器，`solve_preserves_success` 證明原來能判定的輸入仍得到同一答案。

| 案例 | 守衛關係 | 執行結果 |
| --- | --- | --- |
| 六子句 `matched` | 一側為 `p`，另一側為 `(p ∨ q) ∧ (p ∨ ¬q)`，兩側等價 | #233 回傳未知。新程序先從四變數六子句化成三變數四子句，再判定可滿足。 |
| `mismatched` | 一側為 `p`，另一側為 `p ∨ q`，在 `p=false, q=true` 時分開 | 查核拒絕該對。原公式可滿足，強行合併會變成不可滿足。 |
| #232 的八子句 `capEscape` | 搜尋找不到符合條件的等價守衛對 | 接上新規則後仍回傳未知。 |

辨識目前要求每對守衛在所有外部賦值上等價，且各守衛只讀群組外名稱。`P_eq_NP_of_fixed_solver` 將未完成的工作定位到寬度至多三且已無可合併對的公式。若能在二進位固定多項式時間內判定所有這些固定點，就可推出 `P = NP`。

依序使用 `work/check-research-lean.ps1` 檢查 `outputs/ResidualSemanticMinorityGuards.lean`、`outputs/ResidualSemanticMinorityGuardCheck.lean`、`outputs/ResidualSemanticMinorityGuardSolver.lean`、`outputs/ResidualSemanticMinorityGuardNative.lean`。本次亦重新核驗提供迭代成本引理的 `outputs/ResidualSharedMinorityTailNative.lean`。
