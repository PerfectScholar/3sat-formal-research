# 里程碑 #238　每組恰三時，衝突分量三點與四點的界線

**研究問題**　#237 已證明分量至多四點仍是 NP 困難。若每組恰三而分量至多三點，是否能在搜尋前確定答案，並從原始輸入辨識這個條件？

- `independentTransversal_of_components` 對任意正整數 `n` 證明，若每組恰有 `n` 個頂點、分組互不重疊、圖無自環且分量至多 `n` 點，就有獨立橫截集。任取 `k` 組會得到 `nk` 個不同頂點。每個分量最多承載 `n` 個，故這些組至少涉及 `k` 個分量。Hall 定理給每組一個不同分量，從各分量各取一點即可避免衝突。
- `ball_exact` 核驗三輪鄰接擴張的精確判準。若從單點出發，三輪後至多三點，就至少有一輪沒有增長，且擴張已到固定點。若真有至多三點的閉合集，三輪擴張也不會超出。`radiusTwo_misses_path` 核驗四點路徑端點在兩輪時只看到三點，第三輪才看齊四點。
- `tryHall_accepts`、`solve_exact`、`solve_poly` 核驗實際二進位 CNF 入口。它讀出組與衝突邊，檢查組大小、頂點唯一性、無自環及分量大小。檢查通過即回傳可滿足，其餘輸入交給原部分求解器。多項式時間界包含原始輸入辨識、邊掃描和去重。Hall 定理用於正確性證明。

| 案例 | 分組與分量 | 核驗結果 |
| --- | --- | --- |
| `threeTriangles` | 三個三選項組，衝突圖是三個三角形 | #235 的入口回傳未知。新入口辨識後判定可滿足。 |
| #235 的 `threeSquares` | 四個三選項組，衝突圖是三個四環 | 三點檢查拒絕，且原實例已核驗無解。#237 的四點子類難度定理覆蓋同一分量上界。 |

依序使用 `work/check-research-lean.ps1` 檢查 `outputs/ResidualTransversalComponentHall.lean`、`outputs/ResidualTransversalComponentCheck.lean`、`outputs/ResidualTransversalComponentHallNative.lean`。
