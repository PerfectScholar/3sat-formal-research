# 里程碑 211　符號表的精確額度與實際入口

里程碑 #211｜依賴深度 D=27（較上一筆 +0）

- `Symbolic.trySolve` 回傳未知，當且僅當額度小於所有因子尾段的選項數乘積最大值。空尾段的乘積為一。這也涵蓋某個因子沒有選項、整體乘積為零，但先處理的尾段已超額的情形。見 `trySolve_none_iff`。
- 共享列下降保留所有舊因子的選項數。一次成功的座標像編譯至多添一個單選項因子。對初始 (m) 子句的三元編碼，收束後的選項乘積仍為 (3^m)，符號額度至多 (10m+3)。(mge4) 時程式必定拒絕建表。見 `Descent.option_counts`、`settle_allowance_le`、`ternary_encode_symbolic_none`。
- 實際三元 CNF 編碼在這一步維持原準備結果，分派到一個成分。對 #210 的 NAE 輸入，已核驗它在符號表拒絕後進入 `checkWithTarget`。見 `encode_prepare`、`encode_dispatch`、`nae_target_route`。

下一步檢查原始選項各自的可行見證，能否在座標像編譯後同時滿足目標檢查匯入的仿射資訊。這會決定是否還能剪枝。
