# 最小共同未決尺度 M

本次稽查定格於核心線新版 #1650。逐筆表從 #1 到 #1650 共 1,650 筆。原 #1–#206 沿用舊編號，新版 #207–#232 依既有對照換號，#233 起使用研究帳本的新版編號。歷史入欄只採各編號當時已核驗的成果。核心工作區與核心對話均未更動。 [固定帳本](../../../work/minimal-common-undecided-1648/ledger-1650.json) · [重編對照](../../../../3sat-milestone-renumbering/outputs/3sat-milestone-crosswalk.md)

## 計算口徑

- 輸入為原始 `CNF Nat`，每條子句至多三個文字，含空子句、空公式、重複文字及恆真子句。使用 Lean 的 `encCNF` 位元編碼。編碼前後保持原式的子句、文字順序和變數名稱。活躍變數數量是原式實際出現的不同名稱數 `CNF.numVars`，包含只出現在恆真子句的名稱。 [位元編碼](./work/complexitylib/CslibFrontier/Computability/Complexity/Problems/SAT.lean:71) · [3-SAT 語言](./work/complexitylib/CslibFrontier/Computability/Complexity/Problems/ThreeSAT.lean:58) · [變數計數](./work/complexitylib/CslibFrontier/Logics/Propositional/CNF/ModelCount.lean:208)
- 納入截至該里程碑已核驗的研究入口，須可直接接收原式，裁決的 SAT 與 UNSAT 均有正確性保證，整個入口含辨識與前處理均有固定多項式位元時間界。若定理對每個固定整數上限成立，准許該入口的所有固定特化。入口每次執行只有原式作為輸入。要求另給實例證書、排列、布局或求解器的內部程序、只有保真轉換的構造、只證出條件式橋接的程序，以及仍使用未具固定多項式時間證書的完整後備者，均不納入。稽查也未另行組裝入口。
- 歷史帳本以「截至當時已核驗」累計。已核驗構造可與後來新增構造並存。數值的單調性若成立，來自歷史集合的納入關係 `S(t) ⊆ S(t+1)`，無須假設研究會收束。本表未知欄位留空，虛線只表示下界。

## 證據

### E01 · 起始快照

帳本登錄的 #1–#76 尚無符合上述條件的原式求解入口。對照過 271 個在此區間首次登錄且可讀的 Lean 模組。#53–#55 的完整搜尋及後續精確包裝缺固定多項式位元成本，#60 的多項式測試只辨識子句形狀，#75 的二元投影依賴另外給定的實例表示。空 CNF 合法且有 0 個活躍變數。在尚未有任何入口的快照，它滿足「所有入口皆未決」。這一段的 0 是以已登錄成果為範圍的精確值。 [#1 帳本](./work/goal-research-state.json:8765) · [原式形狀測試](./outputs/AutarkyDirectProjection.lean:8) · [投影入口型別](./outputs/ResidualCrossingProjectionComplexity.lean) · [歷史候選索引](historical-entry-inventory.tsv)

### E77 · 二元縮短與前兩個延伸

`CanonicalResidual.LocalBinary.tryBinary` 用二元背景檢查三文字列能否縮短。若某列的三個「只有我為真」探測都成功，該列至少有三個不同名稱。因此任何至多兩個活躍變數的合法原式都不會留下待縮短的列。獨立 Lean 稽查證出此結論，包含同一名稱在一列內重複或反號的情形。

三變數原式 `(x₀ ∨ x₁ ∨ x₂)` 依序對 #77 的 `tryBinary`、#78 的 `tryBatch`、#79 的 `tryGroups` 都回傳 `none`。這三個入口是相應快照納入的入口。其不裁決經 Lean 核驗，證明使用二元 CNF 的模型集對逐位多數決封閉，以及此案例不具該封閉性。 [#77 入口](./outputs/ResidualBinarySaturationEntry.lean:64) · [#78 入口](./outputs/ResidualBinaryBatchEntry.lean:16) · [#79 入口](./outputs/ResidualBinaryPairEntry.lean:26) · [普遍下界的 Lean 核驗](CheckUniversalBounds.lean:180) · [共同未決證書](CheckCommonWitnesses.lean)

### E80 · 共用主元

#80 的 `tryCommon` 已能裁決原來的單列三變數案例。把三個只使用單一名稱的恆真三文字列各自加回原式，可另測同樣只有三個活躍變數，但沒有共用主元的原式。Lean 證出這個新案例對當時四個入口皆回傳 `none`，因此 #80 的 M 仍是 3。 [#80 入口](./outputs/ResidualCommonPivotNative.lean:150)

### E81 · 釘住一個變數後再縮短

#81 的 `tryLook` 會尋找可成功探查的名稱。對任何有至多三個活躍變數的公式，若已有至多兩個則沿用 #77。其餘情況選一個活躍名稱，兩個分支各自多一個單位子句。若某個三文字列有重複變數，#77 的理由仍然適用。若三個名稱不同，這一列必含被釘住的名稱，它在該分支的真值固定，因此三個獨真探測不可能全成功。兩邊皆能裁決，故共同未決至少有四個活躍變數。 [#81 入口及正確性](./outputs/ResidualBinaryLookahead.lean:113) · [#81 整體位元時間](./outputs/ResidualBinaryLookaheadNative.lean:53) · [普遍下界的 Lean 核驗](CheckUniversalBounds.lean:245)

四變數共同未決案例由八條子句組成。對 `{0,1,2,3}` 的每個三元素子集，同時加入全正與全負的三文字子句。恰有兩個變數為真時滿足。它及其所有單變數釘值分支的模型集都無法由同一名稱上的二元 CNF 精確表示。證據是對三組滿足賦值逐位取多數可得到不滿足解。原式也沒有一個名稱出現在每一列。Lean 證出 #81 的全部相關入口、#82 的純文字前處理及之後截至 #86 已納入的原式入口在此例均回傳 `none`。所以此區間 `M = 4`。#87 的對齊入口新裁決此例為 SAT。從 #87 到 #155，保留 `M ≥ 4`，精確值及有限上界未確認。四變數例在 #87 後不再當作共同未決證據。 [共同未決證書](CheckCommonWitnesses.lean) · [#82 純文字前置入口](./outputs/ResidualPureSweepNative.lean:54) · [#86 守衛入口](./outputs/ResidualGuardDiscovery.lean:158) · [#87 對齊入口](./outputs/ResidualGuardCanonical.lean:117)

早期已納入的 #94 `TwoTerminal.tryBinary k` 雖有固定參數，完工仍要求殘式所有列長度至多二。只證明剩餘變數少，無法排除原樣保留的三文字列。#92 的布林閉包判決要接到完整正確性，另需反證完備性。#153 接收準備後的 `Board`，#155 接收帶排程的 `Schedule`。這些證據不足以將尚缺上界的早期區段填成精確值。 [#92 尚待條件](./outputs/ResidualConsequenceClosureNative.lean:170) · [#94 的未決判據](./outputs/ResidualTwoTerminalEntry.lean:54) · [#153 板面入口](./outputs/ResidualPhaseComponentDecision.lean:102) · [#155 排程入口](./outputs/ResidualPhaseBucketRun.lean:82)

### E156 · 固定上限入口族

#156 登錄 `CanonicalResidual.PhaseJoin.Alias.solveCNF k`。Lean 已在當時核驗其部分正確性 `solveCNF_exact`，以及對每個固定 `k` 的 `solveCNF_poly`。本次另外以相同入口定義核驗 `milestone156_cover`。

`∀ f : CNF Nat, ∃ k answer, Alias.solveCNF k f = some answer`

給定原式，取上限為原始因子網路的活躍名稱數。每次消元的邊界只含目前的名稱，消元也不增加活躍名稱。選出的任一可用主元因此都不會撞上該上限。既定輪數走完後，入口回傳 `some`，答案由原有 `solveCNF_exact` 保證。這個結論對整個輸入域成立，僅靠 #156 的構造便足以讓共同未決集合為空。#157 另有一個可取足夠大固定上限的 `Gate.solveCNF`，時間位置晚一筆。 [#156 帳本](./work/goal-research-state.json:4369) · [原有正確性和時間](./outputs/ResidualPhaseAliasRun.lean:170) · [獨立 Lean 覆蓋證書](CheckUniversalBounds.lean:55) · [公理依賴](lean-axioms.txt) · [#157 的獨立入口](./outputs/ResidualPhaseGateDecision.lean:73)

各公式可由不同的固定上限入口裁決，精確的量詞是「對每份原式，存在一個入口」。單一統一求解器需要「存在一個入口，對每份原式都能裁決」。若把 `k` 交給一支程式依輸入決定，#156 的定理未給這支程式一個涵蓋所有輸入的固定多項式位元時間界。因此 (M=∞) 在此量的是入口族的聯集，不能推出 (P=NP)。

## 可重現性與範圍

歷史來源為里程碑帳本、改號對照及帳本所指的 Lean 宣告。核心目錄沒有可逐里程碑 checkout 的 Git 歷史。早期以登錄證據定位可用的版本及入口，並以目前保留的相同具名宣告重播。沒有替存在更動但未封存的工作草稿推定日期。#156 以後每筆沿用當時已核驗的覆蓋證書，無須重新枚舉後續入口。

`CheckUniversalBounds.lean` 使用專案的 Lean 4.36.0-rc2，以及原工作區 `work/lean436-artifacts`、`work/complexitylib/.lake/build/lib/lean` 與該專案 `.lake/packages/*/.lake/build/lib/lean` 作為 `LEAN_PATH`。只在此稽查目錄執行 Lean，不產出或改寫核心 `.olean`。 [逐筆表](M-per-milestone.tsv) · [區間表](M-intervals.tsv) · [演化曲線](M-evolution.png) · [快照雜湊](snapshot-sha256.txt)


