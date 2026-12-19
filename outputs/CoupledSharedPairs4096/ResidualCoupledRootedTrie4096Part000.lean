import ResidualCoupledRootedTrie4096Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Part000

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x54dc31c8⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31c9⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31ca⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31cb⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31cc⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31cd⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31ce⟩], 16507⟩,
  ⟨[⟨1, 0x54dc31cf⟩], 16507⟩,
  ⟨[⟨1, 0x54e431d5⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d1⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d0⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d2⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d3⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d4⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d6⟩], 16508⟩,
  ⟨[⟨1, 0x54e431d7⟩], 16508⟩]

private theorem payload0_pass : checkPacked original 19003 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 19003 19019 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x54ec31d9⟩], 16509⟩,
  ⟨[⟨1, 0x54ec31d8⟩], 16509⟩,
  ⟨[⟨1, 0x54ec31da⟩], 16509⟩,
  ⟨[⟨1, 0x54ec31db⟩], 16509⟩,
  ⟨[⟨1, 0x54ec31dd⟩], 16509⟩,
  ⟨[⟨1, 0x54ec31df⟩], 16509⟩,
  ⟨[⟨1, 0x54f431e0⟩], 16510⟩,
  ⟨[⟨1, 0x54f431e1⟩], 16510⟩,
  ⟨[⟨1, 0x54f431e3⟩], 16510⟩,
  ⟨[⟨1, 0x54f431e4⟩], 16510⟩,
  ⟨[⟨1, 0x54f431e5⟩], 16510⟩,
  ⟨[⟨1, 0x54f431e7⟩], 16510⟩,
  ⟨[⟨1, 0x55b432c3⟩], 16512⟩,
  ⟨[⟨1, 0x55b432c1⟩], 16512⟩,
  ⟨[⟨1, 0x55b432bd⟩], 16512⟩,
  ⟨[⟨1, 0x55b432bf⟩], 16512⟩]

private theorem payload1_pass : checkPacked original 19019 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 19019 19035 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x55bc32cb⟩], 16513⟩,
  ⟨[⟨1, 0x55bc32c9⟩], 16513⟩,
  ⟨[⟨1, 0x55bc32c5⟩], 16513⟩,
  ⟨[⟨1, 0x55bc32c4⟩], 16513⟩,
  ⟨[⟨1, 0x55bc32c7⟩], 16513⟩,
  ⟨[⟨1, 0x55c432d3⟩], 16514⟩,
  ⟨[⟨1, 0x55c432d1⟩], 16514⟩,
  ⟨[⟨1, 0x55c432cd⟩], 16514⟩,
  ⟨[⟨1, 0x55c432cc⟩], 16514⟩,
  ⟨[⟨1, 0x55c432cf⟩], 16514⟩,
  ⟨[⟨1, 0x55c432d0⟩], 16514⟩,
  ⟨[⟨1, 0x55c432d2⟩], 16514⟩,
  ⟨[⟨1, 0x55cc32db⟩], 16515⟩,
  ⟨[⟨1, 0x55cc32d9⟩], 16515⟩,
  ⟨[⟨1, 0x55cc32d5⟩], 16515⟩,
  ⟨[⟨1, 0x55cc32d4⟩], 16515⟩]

private theorem payload2_pass : checkPacked original 19035 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 19035 19051 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x55cc32d7⟩], 16515⟩,
  ⟨[⟨1, 0x55d432e3⟩], 16516⟩,
  ⟨[⟨1, 0x55d432e1⟩], 16516⟩,
  ⟨[⟨1, 0x55d432dd⟩], 16516⟩,
  ⟨[⟨1, 0x55d432df⟩], 16516⟩,
  ⟨[⟨1, 0x55d432e2⟩], 16516⟩,
  ⟨[⟨1, 0x55d432e0⟩], 16516⟩,
  ⟨[⟨1, 0x55d432de⟩], 16516⟩,
  ⟨[⟨1, 0x55d432dc⟩], 16516⟩,
  ⟨[⟨1, 0x569433bf⟩], 16518⟩,
  ⟨[⟨1, 0x569433b9⟩], 16518⟩,
  ⟨[⟨1, 0x569433b8⟩], 16518⟩,
  ⟨[⟨1, 0x569433ba⟩], 16518⟩,
  ⟨[⟨1, 0x569433bb⟩], 16518⟩,
  ⟨[⟨1, 0x569433bc⟩], 16518⟩,
  ⟨[⟨1, 0x569433bd⟩], 16518⟩]

private theorem payload3_pass : checkPacked original 19051 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 19051 19067 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x569433be⟩], 16518⟩,
  ⟨[⟨1, 0x569c33c0⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c1⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c2⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c3⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c4⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c5⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c6⟩], 16519⟩,
  ⟨[⟨1, 0x569c33c7⟩], 16519⟩,
  ⟨[⟨1, 0x56a433cf⟩], 16520⟩,
  ⟨[⟨1, 0x56a433c9⟩], 16520⟩,
  ⟨[⟨1, 0x56a433cd⟩], 16520⟩,
  ⟨[⟨1, 0x56a433c8⟩], 16520⟩,
  ⟨[⟨1, 0x56a433ca⟩], 16520⟩,
  ⟨[⟨1, 0x56a433cb⟩], 16520⟩,
  ⟨[⟨1, 0x56a433cc⟩], 16520⟩]

private theorem payload4_pass : checkPacked original 19067 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 19067 19083 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x56a433ce⟩], 16520⟩,
  ⟨[⟨1, 0x56ac33d7⟩], 16521⟩,
  ⟨[⟨1, 0x56ac33d1⟩], 16521⟩,
  ⟨[⟨1, 0x56ac33d0⟩], 16521⟩,
  ⟨[⟨1, 0x56ac33d2⟩], 16521⟩,
  ⟨[⟨1, 0x56ac33d3⟩], 16521⟩,
  ⟨[⟨1, 0x56ac33d5⟩], 16521⟩,
  ⟨[⟨1, 0x56b433df⟩], 16522⟩,
  ⟨[⟨1, 0x56b433d9⟩], 16522⟩,
  ⟨[⟨1, 0x56b433dd⟩], 16522⟩,
  ⟨[⟨1, 0x56b433d8⟩], 16522⟩,
  ⟨[⟨1, 0x56b433db⟩], 16522⟩,
  ⟨[⟨1, 0x56b433dc⟩], 16522⟩,
  ⟨[⟨1, 0x56b433de⟩], 16522⟩,
  ⟨[⟨1, 0x3004400d⟩], 9799⟩,
  ⟨[⟨1, 0x303c400e⟩], 19097⟩]

private theorem payload5_pass : checkPacked original 19083 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 19083 19099 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x2dc419c⟩], 5058⟩,
  ⟨[⟨1, 0x31c44127⟩], 18815⟩,
  ⟨[⟨1, 0x31c4419f⟩], 18831⟩,
  ⟨[⟨1, 0x42d4412d⟩], 17586⟩,
  ⟨[⟨1, 0x2dc41a0⟩], 5248⟩,
  ⟨[⟨1, 0x44944120⟩], 17654⟩,
  ⟨[⟨1, 0x30e440ab⟩], 18749⟩,
  ⟨[⟨1, 0x307441a2⟩], 18732⟩,
  ⟨[⟨1, 0x5a3c417a⟩], 17909⟩,
  ⟨[⟨1, 0x30e44121⟩], 18756⟩,
  ⟨[⟨1, 0x31544180⟩], 18781⟩,
  ⟨[⟨1, 0x520841a3⟩], 11933⟩,
  ⟨[⟨1, 0x361041a4⟩], 5957⟩,
  ⟨[⟨1, 0x26c41a5⟩], 4304⟩,
  ⟨[⟨1, 0x25c41a6⟩], 5557⟩,
  ⟨[⟨1, 0x587c418d⟩], 17814⟩]

private theorem payload6_pass : checkPacked original 19099 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 19099 19115 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x315441a8⟩], 18783⟩,
  ⟨[⟨1, 0x3c7c410c⟩], 17348⟩,
  ⟨[⟨1, 0x32b841a9⟩], 4991⟩,
  ⟨[⟨1, 0x348841aa⟩], 5515⟩,
  ⟨[⟨1, 0x303c411b⟩], 19097⟩,
  ⟨[⟨1, 0x53044126⟩], 18926⟩,
  ⟨[⟨1, 0x52244168⟩], 18886⟩,
  ⟨[⟨1, 0x5844412a⟩], 17791⟩,
  ⟨[⟨1, 0x30e4412f⟩], 18750⟩,
  ⟨[⟨1, 0x58444193⟩], 17783⟩,
  ⟨[⟨1, 0x45ac411f⟩], 16895⟩,
  ⟨[⟨1, 0x3d9440da⟩], 17376⟩,
  ⟨[⟨1, 0x31c440d8⟩], 18821⟩,
  ⟨[⟨1, 0x31544114⟩], 18797⟩,
  ⟨[⟨1, 0x58444167⟩], 17794⟩,
  ⟨[⟨1, 0x30744190⟩], 18729⟩]

private theorem payload7_pass : checkPacked original 19115 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 19115 19131 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 19003 19131 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Part000
