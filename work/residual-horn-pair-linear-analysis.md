# 第 126 筆里程碑　線性三元公式是合併固定點

每條子句包含三個相異變數，任意兩條不同的子句至多共用一個變數。固定任意兩個變數後，空子句仍未出現。若產生單位子句，其來源的三個變數恰可組成已固定的兩個變數與該單位變數。傳播單位變數會滿足來源子句，其他子句至多再少掉三者中的一個，故仍各有至少兩個文字。`scans_two_pins_false` 將這個論證連到深度零反駁器，`linear_fixed` 證明整套反覆合併輸出原式。

在 Porschen、Speckenmeyer、Zhao 公開的 81 子句表上，Lean 核心驗證一棵分支反駁證書。轉錄的資料含 38 個實際出現的變數，編號上限是 42。刪掉 $(x_1 \lor x_{38} \lor \neg x_{32})$ 後有一個已驗證的模型，且任何模型都使被刪子句為假，因此必有 $x_1=x_{38}$。兩個公式皆原樣通過合併，且在可滿足公式上，該等值未被辨識。這個公式族的合併次數與節省的殘式大小皆為零。 [原始子句表](https://kups.ub.uni-koeln.de/54898/1/zaik2006-520.pdf)

`fixed_complete` 在 Lean 證明寬度至多三且滿足 `run f = f` 的承諾輸入上，可滿足性仍為 NP 完全。`P_eq_NP_of_fixed_solver` 給出原目標的精確接口。只要對這個承諾輸入族給出統一、原生且經證明的多項式時間判定，就能推出 P = NP。線性三元子類已知為 NP 完全，這個子類的複雜度分類引用文獻。 [Scheder 的論文](https://arxiv.org/abs/0708.2336)

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 重跑 `ResidualHornPairLinearBarrier`、`ResidualHornPairLinearFixtures`、`ResidualHornPairFixedBridge`。Lean 4.36.0-rc2 通過三個模組、兩項執行檢查及反駁證書。已列出的定理只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

後續檢驗線性固定點上，子句交錯如何在多一次決策後產生反駁。先找出可形式化的局部延伸條件，辨別哪些新增證據能由固定深度探測取得，哪些需要跨越此條件的全域構造。
