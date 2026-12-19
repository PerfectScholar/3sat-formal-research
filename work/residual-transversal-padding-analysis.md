# 里程碑 #236　每組恰三的獨立橫截集仍是 NP 困難

**研究問題**　#235 的難度歸約允許一到三個選項。能否把每組補成恰好三個選項，仍保留答案、度數上界及小衝突分量？

- 從 #235 的三個四環無解實例刪除邊 `(0,2)`。`opened_forces` 證明省去這條邊後，每個有效選點都必須同時選中兩端，否則會得到原無解實例的橫截集。固定選點 `{0,2,6,7}` 可行。把新選項 `12` 接到必選的 `0` 上後，`padding_forbidden` 證明新選項必定不能選。
- 每個缺位使用一份帶獨立標記的構造。`pad_exact` 證明可從原選點延伸，也可從補位後的解投影回原選點。`bare_padding_loses_rejection` 核驗兩個單選項互衝的例子，直接補入任選的新點會讓無解變有解，帶約束的補位保留無解。
- 一個缺位增加十二個構造頂點及一個補位點、四個三選項組和十二條邊。`pad_partition`、`pad_degree`、`pad_components`、`pad_size` 與 `pad_vertices` 核驗分組互不相交、每點至多兩個衝突鄰居、每個分量最多五點及精確規模。舊頂點與各份構造間皆沒有衝突邊。`pad_poly` 涵蓋缺位辨識、新標記、建組和建邊。
- `exactDecision_hard` 從有界出現的 3-SAT 做二進位多項式歸約，證明每組恰三、每點度至多二、每個分量至多五點時，判定仍是 NP 困難。`reduceExact_shape` 對所有輸入核驗歸約輸出符合這些承諾。

目前的難度歸約使用五點分量。#235 的四點分量實例已證明每組恰三仍可能無解，四點分量子類的判定複雜度在本次尚未確定。

依序使用 `work/check-research-lean.ps1` 檢查 `outputs/ResidualTransversalPaddingGadget.lean`、`outputs/ResidualTransversalPadding.lean`、`outputs/ResidualTransversalPaddingShape.lean`、`outputs/ResidualTransversalPaddingNative.lean`。
