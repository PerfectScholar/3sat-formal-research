# 第 129 筆里程碑　任意固定探測深度的障壁

若每個含 $1\le t\le k+2$ 條超邊的子集合至少涵蓋 $2t+1$ 個頂點，局部域可從起始指派延伸到任何深度 $d\le k$ 的必要分支。深度預算由最初固定的變數數量與剩餘決策數相加而來。對三元超圖的 NAE 編碼，Lean 驗證任意兩個相異變數的四種固定取值都無法由深度 $d$ 駁倒。未固定變數的掃描也無法駁倒原式，所有深度至多 $k$ 的符號等值合併均原樣輸出。`depth_one_scheduled_fixed` 涵蓋里程碑 128 的共現優先流程。

Erdős 與 Hajnal 的定義 13.2 在均勻度三時正給出 $2t+1$ 的條件。其定理 13.3 與推論 13.4 提供任意有限門檻的不可二著色有限超圖。合併這條文獻結果與 `unsat_fixed_of_expansion`，每個固定深度上限都有不可滿足的三元公式能原樣通過整個流程。Lean 核驗了從超圖條件到公式障壁的推導，文獻中的一般存在性證明尚未移植至 Lean。 [Erdős 與 Hajnal，1966，§13](https://users.renyi.hu/~p_erdos/1966-07.pdf#page=35)

從最小不可二著色超圖刪除一條超邊後，每個模型都讓被刪超邊的頂點同色。Lean 證明可選到兩個仍出現的變數，它們在所有模型中相等，而且兩種共同取值都可延伸。任意深度不超過設定上限時，這條真實等值仍未被辨識。`removed_ports_separated` 給出這些接點的距離界。`largeUnions_glue_deleted` 證明只在被刪超邊的頂點上接合另一個三元超圖時，兩側的小集合擴張條件能保留。

Fano 平面提供一個完全以 Lean 核驗的具體深度零案例。它符合門檻二，存在三條超邊的聯集只有六個頂點，因此無法套用門檻三。執行測試確認深度零沒有符號證據，深度一則列出 42 條證據。

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 核驗 `ResidualHornPairSaturation`、`ResidualNAEClosedDomains`、`ResidualNAEClosureBarrier`、`ResidualNAEClosureFixtures`、`ResidualTwoTerminalNAEBarrier`、`ResidualHornPairAllDepthBarrier`、`ResidualHornPairAllDepthMinimal`、`ResidualHornPairAllDepthFixtures`、`ResidualNAEEqualityPorts`。執行樣本之外，已證明的範圍以各定理前提為準。

下一個命題是用已驗證的等值接合方式，把一般的 NAE 三元公式化簡到任意固定深度都原樣通過的公式族，並核算二進位變數名稱與輔助子句的成本。一般 3-SAT 的統一多項式時間判定仍待證明。
