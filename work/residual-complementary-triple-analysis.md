# 里程碑 #243　從原始條款辨識並收縮互補三元組

**研究問題**　#242 將一個三元析取擴成五組。給定沒有標籤資訊的原始 CNF，能否辨識同類構造、精確回復其外部約束，並以可核驗的成本反覆消去？

- `extension_exact`。互補的內部三元組允許六種賦值。每條跨界條款要求兩個不同內部變數的二元析取，或者它的外部文字成立。單一二元析取最多排除兩種內部賦值，因此任何兩條跨界要求都有共同延伸。三個外部文字都為假時，只需檢查六種狀態。若有延伸，投影為恆真。若沒有，投影恰為三個外部文字的析取。`failure_requires_full_denials` 與 `equal_sign_denies_one` 核驗失敗至少要求每條二元要求各排除兩種狀態。
- `contract_exact`、`tryContract_exact`。從原始二進位 CNF 依序嘗試候選三元條款，依文字內容辨識互補條款，並掃描所有觸及三個內部變數的條款。接受後保留外部賦值的完整延伸關係。`intact_contracts` 將五條縮成一條。`shifted_disappears` 只改一個內部文字的符號，結果五條都可移除。`external_use_refuses` 核驗額外的未吸收內部約束會讓辨識拒絕。
- `tryContract_decreases`、`tryContract_length_le`、`finish_fixed`、`finish_poly`。每次命中至少減少兩條，並使完整二進位編碼長度單調不增。在原條款數以內的輪次達到固定點，時間界涵蓋候選辨識、失敗掃描、投影與全部迭代。`finish_two_templates` 核驗兩個不同案例在同一輸入中可依次收縮。`solve_exact` 與 `solve_poly` 將固定點化簡接到既有部分求解入口。

這個收縮專用於通過核驗的互補三元組。任意 3-SAT 經此固定點化簡後的統一確定性多項式時間判定仍待證明。

重跑時使用 `work/check-research-lean.ps1 -Source <模組路徑>`，依序檢查 `ResidualComplementaryTriple`、`ResidualComplementaryTripleRead`、`ResidualComplementaryTripleProject`、`ResidualComplementaryTripleReadNative`、`ResidualComplementaryTripleNative`、`ResidualComplementaryTripleIterate`。各模組原始碼位於 `outputs/`。
