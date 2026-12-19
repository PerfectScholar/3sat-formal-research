# 第 130 筆里程碑　固定深度下原樣通過的公式仍是 NP 完全

沿用工作區已有的正文字精確一真歸約，先把每條來源子句換成四條正文字 NAE 子句。每條 NAE 子句使用三個私有副本，再用刪邊等值構造接回來源變數。根變數用偶數編碼，副本與輔助變數用奇數配對編碼。Lean 核驗每次接合都保留小集合擴張，以及雙向的可滿足性對應。

若每個等值構造含 $m$ 條超邊，合法的 $n$ 子句來源恰產生 $8(1+3m)n$ 條三元 CNF 子句。`compileFixed_poly` 另外驗證二進位名稱、列舉和整個輸出流程的確定性多項式時間界。證明也涵蓋無效來源語法，使用固定不可滿足實例。

對任意固定上限 $k$，`compileFixed_shape` 驗證深度至多 $k$ 的直接探測一律回傳未發現矛盾，所有相同深度的符號合併也都原樣輸出。`capFixed_npComplete_of_expansion` 證明在這個承諾類別上，可滿足性仍是 NP 完全。每個有限門檻的構造存在性由前一輪採用的 Erdős–Hajnal 定理提供。這項一般存在性證明尚未形式化。 [原始論文 §13](https://users.renyi.hu/~p_erdos/1966-07.pdf#page=35)

先在固定版本的複雜度函式庫建置 `CslibFrontier.Computability.Complexity.Problems.NAEThreeSAT`。再用 `work/check-research-lean.ps1 -Source outputs/<模組>.lean` 依序核驗 `ResidualNAEWireGadget`、`ResidualNAEWireLayout`、`ResidualNAEWireSemantics`、`ResidualNAEWireFixed`、`ResidualNAEWireNative`、`ResidualNAEWireComplexity`。此輪檢查的是定理與歸約，未量測整體求解時間。

後續檢驗能否在沒有原始編號的情況下辨識接合結構、還原跨區等值並證明其成本界。從構造的像中還原來源只處理該像，一般固定點仍需新的求解結構。
