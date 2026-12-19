# 里程碑 208　固定群組寬度的 Fano 區分

里程碑 #208｜依賴深度 D=27（較上一筆 +0）

- 將群組寬度固定為三。Lean 證明 Fano 的單變數條件檢查回傳未知，雙變數條件檢查則拒絕同一輸入。比較定理為 `fano_pin_separation_at_three`。
- 固定任意一個來源位元後，每個至多三子句的局部群組都能為每個未固定座標提供一對只差該座標的解。三元 XOR 封閉性配合這些方向，足以生成整個條件切片。將此論證移到實際編碼因子後，可排除任意列寬、任意輪數的單變數仿射推論。見 `AffineCoordinateSpan.reaches`、`direction_for_three` 和 `three_affine_under_pin`。

下一個可檢驗的問題是在高圍長 NAE 的局部子族中，用葉節點延伸建立同類方向證書，並控制雙變數條件所迫使的第三個值。`acceptsComponentRows` 的一般時間前提仍待證明。
