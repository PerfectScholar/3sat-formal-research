import ResidualCoupledSharedPairs4096Table

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part000

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List SharedStep := [
  ⟨[.single 12744 (2715, true)], 16507⟩,
  ⟨[.single 12745 (2715, true)], 16507⟩,
  ⟨[.single 12746 (2715, true)], 16507⟩,
  ⟨[.single 12747 (2715, true)], 16507⟩,
  ⟨[.single 12748 (2715, true)], 16507⟩,
  ⟨[.single 12749 (2715, true)], 16507⟩,
  ⟨[.single 12750 (2715, true)], 16507⟩,
  ⟨[.single 12751 (2715, true)], 16507⟩,
  ⟨[.single 12757 (2716, true)], 16508⟩,
  ⟨[.single 12753 (2716, true)], 16508⟩,
  ⟨[.single 12752 (2716, true)], 16508⟩,
  ⟨[.single 12754 (2716, true)], 16508⟩,
  ⟨[.single 12755 (2716, true)], 16508⟩,
  ⟨[.single 12756 (2716, true)], 16508⟩,
  ⟨[.single 12758 (2716, true)], 16508⟩,
  ⟨[.single 12759 (2716, true)], 16508⟩]

private theorem payload0_pass : checkShared table 19003 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 19003 19019 :=
  checkShared_advances payload0_pass

private def payload1 : List SharedStep := [
  ⟨[.single 12761 (2717, true)], 16509⟩,
  ⟨[.single 12760 (2717, true)], 16509⟩,
  ⟨[.single 12762 (2717, true)], 16509⟩,
  ⟨[.single 12763 (2717, true)], 16509⟩,
  ⟨[.single 12765 (2717, true)], 16509⟩,
  ⟨[.single 12767 (2717, true)], 16509⟩,
  ⟨[.single 12768 (2718, true)], 16510⟩,
  ⟨[.single 12769 (2718, true)], 16510⟩,
  ⟨[.single 12771 (2718, true)], 16510⟩,
  ⟨[.single 12772 (2718, true)], 16510⟩,
  ⟨[.single 12773 (2718, true)], 16510⟩,
  ⟨[.single 12775 (2718, true)], 16510⟩,
  ⟨[.single 12995 (2742, true)], 16512⟩,
  ⟨[.single 12993 (2742, true)], 16512⟩,
  ⟨[.single 12989 (2742, true)], 16512⟩,
  ⟨[.single 12991 (2742, true)], 16512⟩]

private theorem payload1_pass : checkShared table 19019 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 19019 19035 :=
  checkShared_advances payload1_pass

private def payload2 : List SharedStep := [
  ⟨[.single 13003 (2743, true)], 16513⟩,
  ⟨[.single 13001 (2743, true)], 16513⟩,
  ⟨[.single 12997 (2743, true)], 16513⟩,
  ⟨[.single 12996 (2743, true)], 16513⟩,
  ⟨[.single 12999 (2743, true)], 16513⟩,
  ⟨[.single 13011 (2744, true)], 16514⟩,
  ⟨[.single 13009 (2744, true)], 16514⟩,
  ⟨[.single 13005 (2744, true)], 16514⟩,
  ⟨[.single 13004 (2744, true)], 16514⟩,
  ⟨[.single 13007 (2744, true)], 16514⟩,
  ⟨[.single 13008 (2744, true)], 16514⟩,
  ⟨[.single 13010 (2744, true)], 16514⟩,
  ⟨[.single 13019 (2745, true)], 16515⟩,
  ⟨[.single 13017 (2745, true)], 16515⟩,
  ⟨[.single 13013 (2745, true)], 16515⟩,
  ⟨[.single 13012 (2745, true)], 16515⟩]

private theorem payload2_pass : checkShared table 19035 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 19035 19051 :=
  checkShared_advances payload2_pass

private def payload3 : List SharedStep := [
  ⟨[.single 13015 (2745, true)], 16515⟩,
  ⟨[.single 13027 (2746, true)], 16516⟩,
  ⟨[.single 13025 (2746, true)], 16516⟩,
  ⟨[.single 13021 (2746, true)], 16516⟩,
  ⟨[.single 13023 (2746, true)], 16516⟩,
  ⟨[.single 13026 (2746, true)], 16516⟩,
  ⟨[.single 13024 (2746, true)], 16516⟩,
  ⟨[.single 13022 (2746, true)], 16516⟩,
  ⟨[.single 13020 (2746, true)], 16516⟩,
  ⟨[.single 13247 (2770, true)], 16518⟩,
  ⟨[.single 13241 (2770, true)], 16518⟩,
  ⟨[.single 13240 (2770, true)], 16518⟩,
  ⟨[.single 13242 (2770, true)], 16518⟩,
  ⟨[.single 13243 (2770, true)], 16518⟩,
  ⟨[.single 13244 (2770, true)], 16518⟩,
  ⟨[.single 13245 (2770, true)], 16518⟩]

private theorem payload3_pass : checkShared table 19051 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 19051 19067 :=
  checkShared_advances payload3_pass

private def payload4 : List SharedStep := [
  ⟨[.single 13246 (2770, true)], 16518⟩,
  ⟨[.single 13248 (2771, true)], 16519⟩,
  ⟨[.single 13249 (2771, true)], 16519⟩,
  ⟨[.single 13250 (2771, true)], 16519⟩,
  ⟨[.single 13251 (2771, true)], 16519⟩,
  ⟨[.single 13252 (2771, true)], 16519⟩,
  ⟨[.single 13253 (2771, true)], 16519⟩,
  ⟨[.single 13254 (2771, true)], 16519⟩,
  ⟨[.single 13255 (2771, true)], 16519⟩,
  ⟨[.single 13263 (2772, true)], 16520⟩,
  ⟨[.single 13257 (2772, true)], 16520⟩,
  ⟨[.single 13261 (2772, true)], 16520⟩,
  ⟨[.single 13256 (2772, true)], 16520⟩,
  ⟨[.single 13258 (2772, true)], 16520⟩,
  ⟨[.single 13259 (2772, true)], 16520⟩,
  ⟨[.single 13260 (2772, true)], 16520⟩]

private theorem payload4_pass : checkShared table 19067 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 19067 19083 :=
  checkShared_advances payload4_pass

private def payload5 : List SharedStep := [
  ⟨[.single 13262 (2772, true)], 16520⟩,
  ⟨[.single 13271 (2773, true)], 16521⟩,
  ⟨[.single 13265 (2773, true)], 16521⟩,
  ⟨[.single 13264 (2773, true)], 16521⟩,
  ⟨[.single 13266 (2773, true)], 16521⟩,
  ⟨[.single 13267 (2773, true)], 16521⟩,
  ⟨[.single 13269 (2773, true)], 16521⟩,
  ⟨[.single 13279 (2774, true)], 16522⟩,
  ⟨[.single 13273 (2774, true)], 16522⟩,
  ⟨[.single 13277 (2774, true)], 16522⟩,
  ⟨[.single 13272 (2774, true)], 16522⟩,
  ⟨[.single 13275 (2774, true)], 16522⟩,
  ⟨[.single 13276 (2774, true)], 16522⟩,
  ⟨[.single 13278 (2774, true)], 16522⟩,
  ⟨[.single 16397 (1536, true)], 9799⟩,
  ⟨[.single 16398 (1543, true)], 19097⟩]

private theorem payload5_pass : checkShared table 19083 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 19083 19099 :=
  checkShared_advances payload5_pass

private def payload6 : List SharedStep := [
  ⟨[.single 16796 (91, true)], 5058⟩,
  ⟨[.single 16679 (1592, true)], 18815⟩,
  ⟨[.single 16799 (1592, true)], 18831⟩,
  ⟨[.single 16685 (2138, true)], 17586⟩,
  ⟨[.single 16800 (91, true)], 5248⟩,
  ⟨[.single 16672 (2194, true)], 17654⟩,
  ⟨[.single 16555 (1564, true)], 18749⟩,
  ⟨[.single 16802 (1550, true)], 18732⟩,
  ⟨[.single 16762 (2887, true)], 17909⟩,
  ⟨[.single 16673 (1564, true)], 18756⟩,
  ⟨[.single 16768 (1578, true)], 18781⟩,
  ⟨[.single 16803 (2625, false)], 11933⟩,
  ⟨[.single 16804 (1730, false)], 5957⟩,
  ⟨[.single 16805 (77, true)], 4304⟩,
  ⟨[.single 16806 (75, true)], 5557⟩,
  ⟨[.single 16781 (2831, true)], 17814⟩]

private theorem payload6_pass : checkShared table 19099 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 19099 19115 :=
  checkShared_advances payload6_pass

private def payload7 : List SharedStep := [
  ⟨[.single 16808 (1578, true)], 18783⟩,
  ⟨[.single 16652 (1935, true)], 17348⟩,
  ⟨[.single 16809 (1623, false)], 4991⟩,
  ⟨[.single 16810 (1681, false)], 5515⟩,
  ⟨[.single 16667 (1543, true)], 19097⟩,
  ⟨[.single 16678 (2656, true)], 18926⟩,
  ⟨[.single 16744 (2628, true)], 18886⟩,
  ⟨[.single 16682 (2824, true)], 17791⟩,
  ⟨[.single 16687 (1564, true)], 18750⟩,
  ⟨[.single 16787 (2824, true)], 17783⟩,
  ⟨[.single 16671 (2229, true)], 16895⟩,
  ⟨[.single 16602 (1970, true)], 17376⟩,
  ⟨[.single 16600 (1592, true)], 18821⟩,
  ⟨[.single 16660 (1578, true)], 18797⟩,
  ⟨[.single 16743 (2824, true)], 17794⟩,
  ⟨[.single 16784 (1550, true)], 18729⟩]

private theorem payload7_pass : checkShared table 19115 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 19115 19131 :=
  checkShared_advances payload7_pass

theorem advances : PivotRup.Advances original 19003 19131 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part000
