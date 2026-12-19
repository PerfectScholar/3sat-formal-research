# 里程碑 231　NAE 的精確單變數投影與雙變數障壁

里程碑 #231｜依賴深度 D=27（較上一筆 +0）

- 固定外部取值後，含 \(x\) 的超邊若其餘變數同色，就要求 \(x\) 取反色。所有相關超邊可同時延伸，當且僅當沒有兩條超邊分別要求相反色。見 `projects_singleton_iff`。
- 對任意消去集合，若兩條超邊只在集合內碰到同一變數，且其餘變數集合互不相交，便有外部取值造成衝突。若某條相關超邊內的每個待消去變數都能由不同於該邊的單點接觸超邊強制同色，也可構造衝突。見 `excludes_two_solo_edges`、`excludes_edge_with_solo_support`。
- 滿足 `LargeUnions edges 2` 的三均一極小不可二著色核心，消去任一出現變數或任兩個變數時，都有外部取值無法延伸。見 `nae_singleton_projects_not_total`、`nae_pair_projects_not_total`。
