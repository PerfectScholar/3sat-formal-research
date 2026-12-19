# 里程碑 #252　重編變數座標後的位元集合 RUP 核驗

**研究問題**　#251 的串列檢查在每條提示上重掃當前已知文字。能否先合併重複文字、消去本段未使用的變數座標，再核驗同一份證書？

- `MaskRup.check_eq`、`MaskRup.checkChunk_eq`。把正、負文字分別編成自然數的位元集合。取集合差得出尚未被否決的文字，再判斷該集合是否為空或恰有一個文字。Lean 證明這給出與 #251 串列檢查完全相同的布林結果，包括子句含重複文字時的情況。
- `restores_of_inverse`、`checkChunk_sound_restored`。用本段實際引用的變數建反查表。Lean 證明，只要反查能在出現的文字上還原原編號，位元集合的局部推導就可在原變數名稱下使用。各段可選各自的座標，仍可透過原子句連接。證書提示順序保留。
- `RupTailMask.checkedChunks`、`RupTailMask.refutes_restored_imports`。核心核驗擴大到首次推出空子句為止的末尾 1,024 步，分 32 段。這個區間用 586 個變數座標、引用 4,455 條較早子句，共讀取 53,684 次提示。獨立比對以標準 LRAT 解析器及 Lean 生成的原公式核對反查表、子句內容與提示順序。

**成本比較**　同一個 256 步樣本與相同的每段 32 步設定下，串列編譯核驗約 28.72 秒，使用原編號的位元集合約 38.47 秒，只保留實際用到的 357 個座標後約 16.87 秒。密集編號的取材與打包約 5.43 秒，含這筆成本共約 22.30 秒。這是本機各一次編譯牆鐘量測，含 Lean 啟動與匯入。1,024 步區段的取材與打包約 5.37 秒，編譯核驗約 273.08 秒。獨立資料比對另掃描一次 LRAT，並以反查表逐一核對引用的子句，實測約 32.42 秒。

每條提示只需固定次數的集合差、聯集與單位文字辨識，操作字串長度由當前座標寬度決定。取材也要掃描所需前綴、建立變數集合、排序並查表。此處核驗的是表示等價與推導健全性，時間數字來自實測。

仍須從原公式證明尾段的早期匯入，才能封閉四變數不可行的核心證明。任意 3-SAT 的確定性最壞情況多項式位元時間仍待證明。

```powershell
python -B work/monotone-four-certificate/extract_mask_rup_tail.py outputs/ResidualMonotoneMaskRupTail.lean --length 1024 --chunk-size 32 --dense
```

依帳本順序以 `work/check-research-lean.ps1 -Source <模組路徑>` 編譯。獨立比對使用與 #250 相同的 `LEAN_PATH`。

```powershell
& work/lean-4.36.0-rc2-windows/bin/lean.exe --run work/monotone-four-certificate/CompareMaskTail.lean work/monotone-four-certificate/joint.lrat
```
