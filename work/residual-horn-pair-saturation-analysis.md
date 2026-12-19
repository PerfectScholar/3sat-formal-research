# 第 125 筆里程碑　反覆合併至固定點

每輪以單位傳播檢查等值與互補的反例，再合併已證得的關係。合併後刪除子句內的重複文字，例如把 `(x ∨ x)` 化為單位子句。每個成功輪都嚴格減少出現的變數。證據清單為空時，停止探測。

- `run_exhausted` 與 `run_idempotent` 證明在原始變數數量所給的輪數內到達固定點，且再執行會輸出相同公式。
- `run_sat` 與 `run_threeSAT_iff` 證明保留可滿足性及三元寬度上界。
- `formula_encoding_bound` 證明原始編碼長度為 $L$ 時，每輪公式至多使用 $4L^2+3L$ 位元。每個變數名稱均來自原公式，文字出現次數與子句數均不增加。`run_poly` 將探測、改寫、去重及迴圈整體納入多帶圖靈機的確定性多項式最壞時間界。

精確三元測試從 21 個變數、23 條子句降至 19 個、11 條，再到 17 個、9 條。第一輪的合併加去重暴露了 $x_3=x_4$。原式與單獨合併後的殘式都找不到這條關係。另一個測試選到較長的二進位代表名稱，變數仍減少，編碼卻從 17,944 增至 70,670 位元。這兩組檢查量到的是結構與編碼大小，尚無下游求解時間的量測。

用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 重跑 `ResidualHornPairNative`、`ResidualHornPairSaturation`、`ResidualHornPairSaturationNative`、`ResidualHornPairSaturationFixtures`。Lean 4.36.0-rc2 通過四個模組及最後十項執行檢查。已列出的定理只使用 `propext`、`Classical.choice` 和 `Quot.sound`。

下一個命題是分析兩兩子句至多共用一個變數的精確三元公式。固定兩個變數至多暴露一個單位子句。若傳播該文字後，其他子句仍各含至少兩個未定文字，就可證明整個公式族直接通過這個固定點。一般固定點的多項式時間判定仍待證明。
