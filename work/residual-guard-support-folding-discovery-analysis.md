# 從兩訊號組直接辨識可折疊的中心

新版 #269 接續 #268 的三元候選搜尋。固定中心訊號後，只找恰含兩個不同訊號的組，包括含重複出現的組。`incident_exact` 證明，從這些組讀到的鄰居恰是能當作折疊見證的鄰居。`valid_incident` 證明，只要一個中心可以折疊，它就恰有兩個不同的這類鄰居。第三個鄰居會產生一組只含中心和該鄰居的條件，使原折疊的完整覆蓋檢查失敗。

新辨識器先為每組抽取至多一對訊號，再逐一掃描中心的相鄰對。取得恰好兩個鄰居後，按它們在原輸入第一次出現的順序選代表，接著執行原本的完整核驗。`chooseDirect_eq_choose` 證明，對任意輸入，直接辨識與原三元枚舉回傳相同的有序三元組，或者都回傳空值。因此 `pickStep_as_choose` 也保留每一次遞迴化簡的結果。

令 \(m\) 為組數、\(L\) 為訊號出現總數。`candidates_length` 證明舊辨識器建立 \(L^3\) 個三元候選。`binaryRows_length` 證明新辨識器保存至多 \(m\) 個二元對。先掃描全部原組，再針對至多 \(L\) 個中心各掃描二元對、原出現順序和原組，最後最多重查一次被選到的中心。比較訊號相等的次數上界為 \(O((L+1)(m+L+1))\)。這個式子計數相等比較。`chooseDirect_poly` 和更新後的 `probeThree_poly` 則以二進位編碼核驗固定的確定性多項式時間，納入建立配對表、辨識失敗時的掃描、實際折疊和 #267 的後續消去。

一般 3-SAT 的遞迴仍可能停在非空殘餘。四種符號組合的無解例在更新後仍回傳未知。

用 Lean `--run` 在同一份輸入交替執行兩個辨識器，各五次。每次都比較完整回傳值。表內是只計辨識的本機中位數，單位為毫秒。這些量測涵蓋找到折疊和搜尋失敗的案例。

| 輸入 | 訊號出現 | 舊候選數 | 原辨識 | 直接辨識 |
| --- | ---: | ---: | ---: | ---: |
| 24 頂點環 | 48 | 110,592 | 13.220 | 0.126 |
| 16 個互不相交的三訊號組 | 48 | 110,592 | 1,015.701 | 0.067 |
| 48 頂點環 | 96 | 884,736 | 117.116 | 0.239 |
| 32 個互不相交的三訊號組 | 96 | 884,736 | 15,847.706 | 0.103 |

在 #268 的 `ResidualGuardSupportFolding` 與 #267 的打包模組可用時，依序以 `work/check-research-lean.ps1 -Source <模組路徑>` 重跑 `outputs/ResidualGuardSupportFoldingDiscovery.lean`、`outputs/ResidualGuardSupportFoldingDiscoveryNative.lean`、`outputs/ResidualGuardSupportFoldingRun.lean`、`outputs/ResidualGuardSupportFoldingNative.lean` 與 `outputs/ResidualGuardSupportFoldingExamples.lean`。

量測使用 `work/guard-support-discovery-benchmark.lean`。從工作區根目錄執行：

```powershell
$researchRoot = (Get-Location).Path
$researchRepo = Join-Path $researchRoot 'work/complexitylib'
$researchLibs = Get-ChildItem -LiteralPath (Join-Path $researchRepo '.lake/packages') -Directory | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@((Join-Path $researchRepo '.lake/build/lib/lean'), (Join-Path $researchRoot 'work/lean436-artifacts')) + @($researchLibs)) -join ';'
& 'work/lean-4.36.0-rc2-windows/bin/lean.exe' --run work/guard-support-discovery-benchmark.lean
```
