# 里程碑 279　二進位寬度二奇偶子句的 NP 困難性

里程碑 #279｜依賴深度 D=27（較上一筆 +0）

- `reduceThree_poly` 核驗從二進位 3-SAT 到每條子句至多兩項奇偶測試的多項式時間歸約。每項測試至多兩個互異名稱。較寬輸入轉為已知矛盾。
- `widthTwoSAT_hard` 證明此形狀的可滿足性判定為 NP 困難。`P_eq_NP_of_widthTwo_decider` 將這個替代求解介面接到既有 3-SAT 定理。原有依賴深度的橋接定理繼續使用。
- 尚待查核同一困難性是否可限制到 `compileVisible` 的實際輸出，且其辨識到的 XOR 定義有受控結構。`acceptsComponentRows` 的全域多項式界仍待證。
