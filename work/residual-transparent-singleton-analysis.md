# 第 135 筆里程碑　批次消去可自由延伸的單變數區域

沿用既有兩端搜尋，只接受內部有一個變數且四種邊界賦值全都可延伸的區域。每個通過的變數在刪除其他子句後仍可自由延伸。Lean 以此核驗可先在原公式收集全部證據，再一次刪除所有觸及這些變數的子句，即使不同候選共享子句。批次刪除恰保留其餘變數能延伸的賦值，並保有二進位編碼下的確定性多項式界。

對上一輪的每個固定端點公式，每個 XOR 輸出都會被不讀編譯標記的搜尋找到。刪去這些輸出恰留下加寬後的來源子句與兩組端點副本的二元子句。若批次程序再刪去其中某條子句，Lean 證明該子句在每個賦值下均為真。因此批次結果和這份明列的殘餘在每個賦值上的評估都相同。若根名字表長度為 $r$，至少刪去 $4r$ 條子句，包含根名字表有重複時重複生成的子句。

固定異值端點、執行批次刪除後，殘餘仍恰好編碼原公式的可滿足性。這使先前的連通固定點障壁精確落在原有殘餘約束，已移除的 XOR 結構本身可在多項式時間內消去。已核驗的成本主要是候選檢查與刪除子句的數量，未量測任意 3-SAT 的整體搜尋節省。

下一輪檢驗能否統一把成對二元子句導出的強制位元收進同一批次，再分析移除端點副本及護欄後仍耦合的來源條件。重跑時用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 依序建置 `ResidualTwoTerminalPhaseNative`、`ResidualTwoTerminalSignedExtension`、`ResidualTwoTerminalSignedStructure`、`ResidualTwoTerminalSignedNative`、`ResidualTransparentSingleton`、`ResidualTwoTerminalSignedPrune`、`ResidualTwoTerminalSignedPruneNative`。
