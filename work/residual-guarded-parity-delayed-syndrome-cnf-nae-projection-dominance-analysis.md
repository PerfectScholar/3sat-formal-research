# 里程碑 245　支配剪枝的精確性

里程碑 #245｜依賴深度 D=27（較上一筆 +0）

- 活躍端點相同時，鄰對要求較少、已滿足子句較多的記錄，可以模擬另一份記錄。若後者的某次分支成功，前者以相同位元也能成功，且輸出保有同一支配關係。見 `recordDominates_exact`、`applyPlan_simulates`。
- 每步刪去被支配記錄，保留的表兩兩不可比，且每個原程序的可達記錄都由一個保留記錄支配。兩種程序的最終表同時為空或同時非空。見 `pruneRecords_antichain`、`runPrunedPlans_cover`、`runPrunedPlans_isEmpty`。
