# 3-SAT 研究

- 目標是用 Lean 核驗適用於任意二進位編碼 3-SAT 的統一確定性求解器、其正確性與固定多項式最壞情況位元時間界，並完成到 (P=NP) 的論證。優先推導數學命題，記清已證範圍與一般情況的缺口。
- 一筆里程碑回答一個有明確結論的研究問題。構造、正確性、成本、求解入口與直接正反例通常合併。研究問題、核心表示或反例排除範圍有實質變化時，另立一筆。完成後附上可重跑的 Lean 證據，按[新版對照表](../../2026-11-29/3sat-milestone-renumbering/outputs/3sat-milestone-crosswalk.md)接續記錄。新版已整理至 #232，後續從 #233 起算。取消例行依賴深度統計。
- 第二次遇到相似的卡法時，主動把兩個案例並排比較，優先檢查能否在展開或搜尋之前，就把那個結構合併、共享或消去。驗證化簡保留答案，並把辨識和後續處理的成本都算進去。

Lean 原始碼在 `outputs/`。原編號與驗證紀錄見 [`work/goal-research-state.json`](work/goal-research-state.json)。驗證入口在 [`work/check-research-lean.ps1`](work/check-research-lean.ps1)。

開發時可選用 [Lean 快速預檢](work/lean-preview/README.md)。登錄正式結果前仍照原入口核驗。
