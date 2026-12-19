# 里程碑 248　互斥條件的切點下界

里程碑 #248｜依賴深度 D=27（較上一筆 +0）

- 每組互斥條件有兩個滿足旗標，恰有一個為真。先讀完每組的第一個變數時，支配比較相等才可能通過，因此剪枝後仍至少有 2^n 列。見 `xor_dominates_only_equal`、`xor_pruned_table_lower`。
- 每份前綴取值要求一份不同的互補後綴。若用一張實際歷史清單覆蓋所有可接受後綴，清單也至少要有 2^n 筆。這個界獨立於比較函式。見 `disjointXor_suffix_disjoint`、`xor_suffix_cover_lower`。
- 同一交叉順序下，位元額度小於 2^n 時，實際剪枝求解器回傳未知。見 `xor_capped_unknown`。
