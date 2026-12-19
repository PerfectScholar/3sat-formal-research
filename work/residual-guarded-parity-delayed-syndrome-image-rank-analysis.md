# 里程碑 215　簽名映像分支的副本一致性列數

里程碑 #215｜依賴深度 D=27（較上一筆 +0）

- 簽名映像中的局部平移可拉回原因子。對每一條共用等式，簽名座標映射也保留求值。這兩項結論仍適用於保留作用域和局部關係的改寫。見 `compiled_saturate_pullback`。
- 對同極性三元編碼，簽名映像候選在線性拉回後仍蘊含副本一致性，故至少有 (M-V) 列。非空輸入的原座標候選恰有 (M-V) 列，實際 `selectBlock` 因此選原座標候選。見 `encoded_image_copy_rank_lower`、`encoded_selectBlock_rows`。
- 若每個子句中的變數在另一子句也有副本，`settle` 在一步後停止，並保留原本的因子清單。NAE 編碼符合此重複條件。見 `encoded_settle_rows`、`nae_repeatsOutside`。
