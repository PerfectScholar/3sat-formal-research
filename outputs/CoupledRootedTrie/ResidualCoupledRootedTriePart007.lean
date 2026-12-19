import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part007

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0xf0c41af⟩], 198⟩,
  ⟨[⟨1, 0xf0c41af⟩], 197⟩,
  ⟨[⟨1, 0x100c41b0⟩], 263⟩,
  ⟨[⟨1, 0x100c41b0⟩], 262⟩,
  ⟨[⟨1, 0x110c41b1⟩], 328⟩,
  ⟨[⟨1, 0x110c41b1⟩], 327⟩,
  ⟨[⟨1, 0x130c41b2⟩], 458⟩,
  ⟨[⟨1, 0x130c41b2⟩], 457⟩,
  ⟨[⟨1, 0x140c41b3⟩], 523⟩,
  ⟨[⟨1, 0x140c41b3⟩], 522⟩,
  ⟨[⟨1, 0x150c41b4⟩], 588⟩,
  ⟨[⟨1, 0x150c41b4⟩], 587⟩,
  ⟨[⟨1, 0x160c41b5⟩], 653⟩,
  ⟨[⟨1, 0x160c41b5⟩], 652⟩,
  ⟨[⟨1, 0x170c41b6⟩], 718⟩,
  ⟨[⟨1, 0x180c40db⟩], 782⟩]

private theorem payload0_pass : checkPacked original 16827 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 16827 16843 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x180c40db⟩], 783⟩,
  ⟨[⟨1, 0x190c40dc⟩], 847⟩,
  ⟨[⟨1, 0x190c40dc⟩], 848⟩,
  ⟨[⟨1, 0x1a0c40dd⟩], 912⟩,
  ⟨[⟨1, 0x1a0c40dd⟩], 913⟩,
  ⟨[⟨1, 0x1b0c40de⟩], 977⟩,
  ⟨[⟨1, 0x1b0c40de⟩], 978⟩,
  ⟨[⟨1, 0x1c0c40df⟩], 1042⟩,
  ⟨[⟨1, 0x1c0c40df⟩], 1043⟩,
  ⟨[⟨1, 0x1d0c40e0⟩], 1107⟩,
  ⟨[⟨1, 0x1d0c40e0⟩], 1108⟩,
  ⟨[⟨1, 0x1e0c40e1⟩], 1172⟩,
  ⟨[⟨1, 0x1e0c40e1⟩], 1173⟩,
  ⟨[⟨1, 0x1f0c40e2⟩], 1237⟩,
  ⟨[⟨1, 0x1f0c40e2⟩], 1238⟩,
  ⟨[⟨1, 0x200c40e3⟩], 1302⟩]

private theorem payload1_pass : checkPacked original 16843 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 16843 16859 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x200c40e3⟩], 1303⟩,
  ⟨[⟨1, 0x210c40e4⟩], 1367⟩,
  ⟨[⟨1, 0x210c40e4⟩], 1368⟩,
  ⟨[⟨1, 0x220c40e5⟩], 1432⟩,
  ⟨[⟨1, 0x220c40e5⟩], 1433⟩,
  ⟨[⟨1, 0x230c40e6⟩], 1497⟩,
  ⟨[⟨1, 0x230c40e6⟩], 1498⟩,
  ⟨[⟨1, 0x240c40e7⟩], 1562⟩,
  ⟨[⟨1, 0x240c40e7⟩], 1563⟩,
  ⟨[⟨1, 0x250c40e8⟩], 1628⟩,
  ⟨[⟨1, 0x250c40e8⟩], 1627⟩,
  ⟨[⟨1, 0x260c40e9⟩], 1693⟩,
  ⟨[⟨1, 0x260c40e9⟩], 1692⟩,
  ⟨[⟨1, 0x270c40ea⟩], 1758⟩,
  ⟨[⟨1, 0x270c40ea⟩], 1757⟩,
  ⟨[⟨1, 0x280c40eb⟩], 1823⟩]

private theorem payload2_pass : checkPacked original 16859 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 16859 16875 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x280c40eb⟩], 1822⟩,
  ⟨[⟨1, 0x290c40ec⟩], 1888⟩,
  ⟨[⟨1, 0x290c40ec⟩], 1887⟩,
  ⟨[⟨1, 0x2a0c40ed⟩], 1952⟩,
  ⟨[⟨1, 0x2a0c40ed⟩], 1953⟩,
  ⟨[⟨1, 0x2b0c40ee⟩], 2017⟩,
  ⟨[⟨1, 0x2b0c40ee⟩], 2018⟩,
  ⟨[⟨1, 0x2c0c40ef⟩], 2082⟩,
  ⟨[⟨1, 0x2c0c40ef⟩], 2083⟩,
  ⟨[⟨1, 0x2d0c40f0⟩], 2147⟩,
  ⟨[⟨1, 0x2d0c40f0⟩], 2148⟩,
  ⟨[⟨1, 0x2e0c40f1⟩], 2212⟩,
  ⟨[⟨1, 0x2e0c40f1⟩], 2213⟩,
  ⟨[⟨1, 0x2f0c40f2⟩], 2277⟩,
  ⟨[⟨1, 0x2f0c40f2⟩], 2278⟩,
  ⟨[⟨1, 0x45c4228e⟩], 8863⟩]

private theorem payload3_pass : checkPacked original 16875 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 16875 16891 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x45c42290⟩], 8863⟩,
  ⟨[⟨1, 0x45cc2294⟩], 8864⟩,
  ⟨[⟨1, 0x45cc2292⟩], 8864⟩,
  ⟨[⟨1, 0x45d42298⟩], 8865⟩,
  ⟨[⟨1, 0x45d42296⟩], 8865⟩,
  ⟨[⟨1, 0x45dc229c⟩], 8866⟩,
  ⟨[⟨1, 0x45dc229a⟩], 8866⟩,
  ⟨[⟨1, 0x45fc22ae⟩], 8893⟩,
  ⟨[⟨1, 0x45fc22ac⟩], 8893⟩,
  ⟨[⟨1, 0x460422b2⟩], 8894⟩,
  ⟨[⟨1, 0x460422b0⟩], 8894⟩,
  ⟨[⟨1, 0x460c22b4⟩], 8895⟩,
  ⟨[⟨1, 0x460c22b6⟩], 8895⟩,
  ⟨[⟨1, 0x461422ba⟩], 8896⟩,
  ⟨[⟨1, 0x461422b8⟩], 8896⟩,
  ⟨[⟨1, 0x463422cc⟩], 8923⟩]

private theorem payload4_pass : checkPacked original 16891 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 16891 16907 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x463422ca⟩], 8923⟩,
  ⟨[⟨1, 0x463c22d0⟩], 8924⟩,
  ⟨[⟨1, 0x463c22ce⟩], 8924⟩,
  ⟨[⟨1, 0x464422d4⟩], 8925⟩,
  ⟨[⟨1, 0x464422d2⟩], 8925⟩,
  ⟨[⟨1, 0x464c22d8⟩], 8926⟩,
  ⟨[⟨1, 0x464c22d6⟩], 8926⟩,
  ⟨[⟨1, 0x466c22e8⟩], 8953⟩,
  ⟨[⟨1, 0x466c22ea⟩], 8953⟩,
  ⟨[⟨1, 0x467422ec⟩], 8954⟩,
  ⟨[⟨1, 0x467422ee⟩], 8954⟩,
  ⟨[⟨1, 0x467c22f0⟩], 8955⟩,
  ⟨[⟨1, 0x467c22f2⟩], 8955⟩,
  ⟨[⟨1, 0x468422f4⟩], 8956⟩,
  ⟨[⟨1, 0x468422f6⟩], 8956⟩,
  ⟨[⟨1, 0x46a42306⟩], 8983⟩]

private theorem payload5_pass : checkPacked original 16907 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 16907 16923 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x46a42308⟩], 8983⟩,
  ⟨[⟨1, 0x46ac230c⟩], 8984⟩,
  ⟨[⟨1, 0x46ac230a⟩], 8984⟩,
  ⟨[⟨1, 0x46b4230e⟩], 8985⟩,
  ⟨[⟨1, 0x46b42310⟩], 8985⟩,
  ⟨[⟨1, 0x46bc2312⟩], 8986⟩,
  ⟨[⟨1, 0x46bc2314⟩], 8986⟩,
  ⟨[⟨1, 0x46dc2324⟩], 9013⟩,
  ⟨[⟨1, 0x46dc2326⟩], 9013⟩,
  ⟨[⟨1, 0x46e4232a⟩], 9014⟩,
  ⟨[⟨1, 0x46e42328⟩], 9014⟩,
  ⟨[⟨1, 0x46ec232c⟩], 9015⟩,
  ⟨[⟨1, 0x46ec232e⟩], 9015⟩,
  ⟨[⟨1, 0x46f42332⟩], 9016⟩,
  ⟨[⟨1, 0x46f42330⟩], 9016⟩,
  ⟨[⟨1, 0x47142344⟩], 9043⟩]

private theorem payload6_pass : checkPacked original 16923 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 16923 16939 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x47142342⟩], 9043⟩,
  ⟨[⟨1, 0x471c2346⟩], 9044⟩,
  ⟨[⟨1, 0x471c2348⟩], 9044⟩,
  ⟨[⟨1, 0x4724234c⟩], 9045⟩,
  ⟨[⟨1, 0x4724234a⟩], 9045⟩,
  ⟨[⟨1, 0x472c2350⟩], 9046⟩,
  ⟨[⟨1, 0x472c234e⟩], 9046⟩,
  ⟨[⟨1, 0x4784237e⟩], 9103⟩,
  ⟨[⟨1, 0x47842380⟩], 9103⟩,
  ⟨[⟨1, 0x478c2382⟩], 9104⟩,
  ⟨[⟨1, 0x478c2384⟩], 9104⟩,
  ⟨[⟨1, 0x47942386⟩], 9105⟩,
  ⟨[⟨1, 0x47942388⟩], 9105⟩,
  ⟨[⟨1, 0x479c238a⟩], 9106⟩,
  ⟨[⟨1, 0x479c238c⟩], 9106⟩,
  ⟨[⟨1, 0x47bc239c⟩], 9133⟩]

private theorem payload7_pass : checkPacked original 16939 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 16939 16955 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 16827 16955 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part007
