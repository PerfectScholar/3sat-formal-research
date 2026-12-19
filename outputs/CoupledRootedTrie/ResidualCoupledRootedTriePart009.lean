import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part009

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x4bac25b8⟩], 9673⟩,
  ⟨[⟨1, 0x4bb425be⟩], 9674⟩,
  ⟨[⟨1, 0x4bb425bc⟩], 9674⟩,
  ⟨[⟨1, 0x4bbc25c2⟩], 9675⟩,
  ⟨[⟨1, 0x4bbc25c0⟩], 9675⟩,
  ⟨[⟨1, 0x4bc425c4⟩], 9676⟩,
  ⟨[⟨1, 0x4bc425c6⟩], 9676⟩,
  ⟨[⟨1, 0x4be425d8⟩], 9703⟩,
  ⟨[⟨1, 0x4be425d6⟩], 9703⟩,
  ⟨[⟨1, 0x4bec25da⟩], 9704⟩,
  ⟨[⟨1, 0x4bec25dc⟩], 9704⟩,
  ⟨[⟨1, 0x4bf425e0⟩], 9705⟩,
  ⟨[⟨1, 0x4bf425de⟩], 9705⟩,
  ⟨[⟨1, 0x4bfc25e2⟩], 9706⟩,
  ⟨[⟨1, 0x4bfc25e4⟩], 9706⟩,
  ⟨[⟨1, 0x4c1c25f6⟩], 9733⟩]

private theorem payload0_pass : checkPacked original 17083 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17083 17099 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x4c1c25f4⟩], 9733⟩,
  ⟨[⟨1, 0x4c2425fa⟩], 9734⟩,
  ⟨[⟨1, 0x4c2425f8⟩], 9734⟩,
  ⟨[⟨1, 0x4c2c25fe⟩], 9735⟩,
  ⟨[⟨1, 0x4c2c25fc⟩], 9735⟩,
  ⟨[⟨1, 0x4c342602⟩], 9736⟩,
  ⟨[⟨1, 0x4c342600⟩], 9736⟩,
  ⟨[⟨1, 0x4c542614⟩], 9763⟩,
  ⟨[⟨1, 0x4c542612⟩], 9763⟩,
  ⟨[⟨1, 0x4c5c2618⟩], 9764⟩,
  ⟨[⟨1, 0x4c5c2616⟩], 9764⟩,
  ⟨[⟨1, 0x4c64261a⟩], 9765⟩,
  ⟨[⟨1, 0x4c64261c⟩], 9765⟩,
  ⟨[⟨1, 0x4c6c2620⟩], 9766⟩,
  ⟨[⟨1, 0x4c6c261e⟩], 9766⟩,
  ⟨[⟨1, 0x62243a6d⟩], 14978⟩]

private theorem payload1_pass : checkPacked original 17099 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17099 17115 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x62243a6b⟩], 14978⟩,
  ⟨[⟨1, 0x625c3a8b⟩], 15008⟩,
  ⟨[⟨1, 0x625c3a89⟩], 15008⟩,
  ⟨[⟨1, 0x62943aa7⟩], 15038⟩,
  ⟨[⟨1, 0x62943aa9⟩], 15038⟩,
  ⟨[⟨1, 0x62cc3ac7⟩], 15068⟩,
  ⟨[⟨1, 0x62cc3ac5⟩], 15068⟩,
  ⟨[⟨1, 0x63043ae5⟩], 15098⟩,
  ⟨[⟨1, 0x63043ae3⟩], 15098⟩,
  ⟨[⟨1, 0x633c3b03⟩], 15128⟩,
  ⟨[⟨1, 0x633c3b01⟩], 15128⟩,
  ⟨[⟨1, 0x63743b1f⟩], 15158⟩,
  ⟨[⟨1, 0x63743b21⟩], 15158⟩,
  ⟨[⟨1, 0x63e43b5b⟩], 15218⟩,
  ⟨[⟨1, 0x63e43b5d⟩], 15218⟩,
  ⟨[⟨1, 0x641c3b7b⟩], 15248⟩]

private theorem payload2_pass : checkPacked original 17115 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17115 17131 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x641c3b79⟩], 15248⟩,
  ⟨[⟨1, 0x64543b99⟩], 15278⟩,
  ⟨[⟨1, 0x64543b97⟩], 15278⟩,
  ⟨[⟨1, 0x648c3bb7⟩], 15308⟩,
  ⟨[⟨1, 0x648c3bb5⟩], 15308⟩,
  ⟨[⟨1, 0x64c43bd5⟩], 15338⟩,
  ⟨[⟨1, 0x64c43bd3⟩], 15338⟩,
  ⟨[⟨1, 0x64fc3bf3⟩], 15368⟩,
  ⟨[⟨1, 0x64fc3bf1⟩], 15368⟩,
  ⟨[⟨1, 0x65343c11⟩], 15398⟩,
  ⟨[⟨1, 0x65343c0f⟩], 15398⟩,
  ⟨[⟨1, 0x65a43c4b⟩], 15458⟩,
  ⟨[⟨1, 0x65a43c4d⟩], 15458⟩,
  ⟨[⟨1, 0x65dc3c6b⟩], 15488⟩,
  ⟨[⟨1, 0x65dc3c69⟩], 15488⟩,
  ⟨[⟨1, 0x66143c89⟩], 15518⟩]

private theorem payload3_pass : checkPacked original 17131 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17131 17147 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x66143c87⟩], 15518⟩,
  ⟨[⟨1, 0x664c3ca7⟩], 15548⟩,
  ⟨[⟨1, 0x664c3ca5⟩], 15548⟩,
  ⟨[⟨1, 0x66843cc5⟩], 15578⟩,
  ⟨[⟨1, 0x66843cc3⟩], 15578⟩,
  ⟨[⟨1, 0x66bc3ce3⟩], 15608⟩,
  ⟨[⟨1, 0x66bc3ce1⟩], 15608⟩,
  ⟨[⟨1, 0x66f43d01⟩], 15638⟩,
  ⟨[⟨1, 0x66f43cff⟩], 15638⟩,
  ⟨[⟨1, 0x67643d3b⟩], 15698⟩,
  ⟨[⟨1, 0x67643d3d⟩], 15698⟩,
  ⟨[⟨1, 0x679c3d5b⟩], 15728⟩,
  ⟨[⟨1, 0x679c3d59⟩], 15728⟩,
  ⟨[⟨1, 0x67d43d79⟩], 15758⟩,
  ⟨[⟨1, 0x67d43d77⟩], 15758⟩,
  ⟨[⟨1, 0x680c3d97⟩], 15788⟩]

private theorem payload4_pass : checkPacked original 17147 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17147 17163 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x680c3d95⟩], 15788⟩,
  ⟨[⟨1, 0x68443db5⟩], 15818⟩,
  ⟨[⟨1, 0x68443db3⟩], 15818⟩,
  ⟨[⟨1, 0x687c3dd1⟩], 15848⟩,
  ⟨[⟨1, 0x687c3dd3⟩], 15848⟩,
  ⟨[⟨1, 0x68b43def⟩], 15878⟩,
  ⟨[⟨1, 0x68b43df1⟩], 15878⟩,
  ⟨[⟨1, 0xd1441b7⟩], 69⟩,
  ⟨[⟨1, 0xd1441b7⟩], 70⟩,
  ⟨[⟨1, 0xd1441b8⟩], 70⟩,
  ⟨[⟨1, 0xe1441b9⟩], 135⟩,
  ⟨[⟨1, 0xe1441b9⟩], 134⟩,
  ⟨[⟨1, 0xe1441ba⟩], 135⟩,
  ⟨[⟨1, 0xf1441bb⟩], 199⟩,
  ⟨[⟨1, 0xf1441bb⟩], 200⟩,
  ⟨[⟨1, 0xf1441bc⟩], 199⟩]

private theorem payload5_pass : checkPacked original 17163 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17163 17179 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0xf1441bc⟩], 200⟩,
  ⟨[⟨1, 0x101441bd⟩], 264⟩,
  ⟨[⟨1, 0x101441bd⟩], 265⟩,
  ⟨[⟨1, 0x101441be⟩], 265⟩,
  ⟨[⟨1, 0x111441bf⟩], 329⟩,
  ⟨[⟨1, 0x111441bf⟩], 330⟩,
  ⟨[⟨1, 0x111441c0⟩], 330⟩,
  ⟨[⟨1, 0x131441c1⟩], 460⟩,
  ⟨[⟨1, 0x131441c1⟩], 459⟩,
  ⟨[⟨1, 0x131441c2⟩], 460⟩,
  ⟨[⟨1, 0x141441c3⟩], 525⟩,
  ⟨[⟨1, 0x141441c3⟩], 524⟩,
  ⟨[⟨1, 0x141441c4⟩], 525⟩,
  ⟨[⟨1, 0x151441c5⟩], 590⟩,
  ⟨[⟨1, 0x151441c5⟩], 589⟩,
  ⟨[⟨1, 0x151441c6⟩], 590⟩]

private theorem payload6_pass : checkPacked original 17179 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17179 17195 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x161441c7⟩], 654⟩,
  ⟨[⟨1, 0x161441c7⟩], 655⟩,
  ⟨[⟨1, 0x161441c8⟩], 655⟩,
  ⟨[⟨1, 0x171441c9⟩], 720⟩,
  ⟨[⟨1, 0x171441c9⟩], 719⟩,
  ⟨[⟨1, 0x181c41ca⟩], 786⟩,
  ⟨[⟨1, 0x181c41ca⟩], 787⟩,
  ⟨[⟨1, 0x181c41cb⟩], 786⟩,
  ⟨[⟨1, 0x181c41cb⟩], 787⟩,
  ⟨[⟨1, 0x191c41cc⟩], 851⟩,
  ⟨[⟨1, 0x191c41cc⟩], 852⟩,
  ⟨[⟨1, 0x191c41cd⟩], 851⟩,
  ⟨[⟨1, 0x191c41cd⟩], 852⟩,
  ⟨[⟨1, 0x1a1c41ce⟩], 916⟩,
  ⟨[⟨1, 0x1a1c41ce⟩], 917⟩,
  ⟨[⟨1, 0x1a1c41cf⟩], 916⟩]

private theorem payload7_pass : checkPacked original 17195 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17195 17211 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17083 17211 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part009
