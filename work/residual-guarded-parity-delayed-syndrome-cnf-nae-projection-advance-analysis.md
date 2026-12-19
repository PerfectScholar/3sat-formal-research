# 里程碑 236　切點狀態的一步更新

里程碑 #236｜依賴深度 D=27（較上一筆 +0）

- 加入一個未指派名稱時，新完成鄰對的兩端都能從舊切點與新增位元讀出。舊摘要和本步新完成鄰對的摘要逐位取 OR，便得到同一份歷史在新切點的摘要。見 `valueAtNext_exact`、`nextFlags_exact`、`nextState_exact`。
- 已知舊歷史無衝突時，`advanceCut` 恰在新歷史無衝突時回傳其精確切點狀態。最後一對造成的衝突會在因子被遺忘前檢查。見 `advanceCut_exact`。
- 初始切點無須知道任何指派。所有鄰對端點皆已處理時，歷史無衝突恰等於投影網路接受。見 `historyOK_empty`、`cutState_empty_eq`、`historyOK_at_end`。
