import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part001

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x5dc43815⟩], 14378⟩,
  ⟨[⟨1, 0x5dc43813⟩], 14378⟩,
  ⟨[⟨1, 0x5dc43814⟩], 14378⟩,
  ⟨[⟨1, 0x5dc43812⟩], 14378⟩,
  ⟨[⟨1, 0x5dcc3818⟩], 14379⟩,
  ⟨[⟨1, 0x5dcc3817⟩], 14379⟩,
  ⟨[⟨1, 0x5dcc3816⟩], 14379⟩,
  ⟨[⟨1, 0x5dcc3819⟩], 14379⟩,
  ⟨[⟨1, 0x5dd4381b⟩], 14380⟩,
  ⟨[⟨1, 0x5dd4381a⟩], 14380⟩,
  ⟨[⟨1, 0x5dd4381d⟩], 14380⟩,
  ⟨[⟨1, 0x5dd4381c⟩], 14380⟩,
  ⟨[⟨1, 0x5ddc3820⟩], 14381⟩,
  ⟨[⟨1, 0x5ddc381f⟩], 14381⟩,
  ⟨[⟨1, 0x5ddc381e⟩], 14381⟩,
  ⟨[⟨1, 0x5ddc3821⟩], 14381⟩]

private theorem payload0_pass : checkPacked original 18107 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18107 18123 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x5de43823⟩], 14382⟩,
  ⟨[⟨1, 0x5de43822⟩], 14382⟩,
  ⟨[⟨1, 0x5de43824⟩], 14382⟩,
  ⟨[⟨1, 0x5de43825⟩], 14382⟩,
  ⟨[⟨1, 0x5dec3829⟩], 14383⟩,
  ⟨[⟨1, 0x5dec3826⟩], 14383⟩,
  ⟨[⟨1, 0x5dec3827⟩], 14383⟩,
  ⟨[⟨1, 0x5dec3828⟩], 14383⟩,
  ⟨[⟨1, 0x5dfc3833⟩], 14408⟩,
  ⟨[⟨1, 0x5dfc3831⟩], 14408⟩,
  ⟨[⟨1, 0x5dfc3832⟩], 14408⟩,
  ⟨[⟨1, 0x5dfc3830⟩], 14408⟩,
  ⟨[⟨1, 0x5e043835⟩], 14409⟩,
  ⟨[⟨1, 0x5e043836⟩], 14409⟩,
  ⟨[⟨1, 0x5e043837⟩], 14409⟩,
  ⟨[⟨1, 0x5e043834⟩], 14409⟩]

private theorem payload1_pass : checkPacked original 18123 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18123 18139 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x5e0c3838⟩], 14410⟩,
  ⟨[⟨1, 0x5e0c3839⟩], 14410⟩,
  ⟨[⟨1, 0x5e0c383b⟩], 14410⟩,
  ⟨[⟨1, 0x5e0c383a⟩], 14410⟩,
  ⟨[⟨1, 0x5e14383d⟩], 14411⟩,
  ⟨[⟨1, 0x5e14383e⟩], 14411⟩,
  ⟨[⟨1, 0x5e14383f⟩], 14411⟩,
  ⟨[⟨1, 0x5e14383c⟩], 14411⟩,
  ⟨[⟨1, 0x5e1c3843⟩], 14412⟩,
  ⟨[⟨1, 0x5e1c3841⟩], 14412⟩,
  ⟨[⟨1, 0x5e1c3840⟩], 14412⟩,
  ⟨[⟨1, 0x5e1c3842⟩], 14412⟩,
  ⟨[⟨1, 0x5e243845⟩], 14413⟩,
  ⟨[⟨1, 0x5e243844⟩], 14413⟩,
  ⟨[⟨1, 0x5e243847⟩], 14413⟩,
  ⟨[⟨1, 0x5e243846⟩], 14413⟩]

private theorem payload2_pass : checkPacked original 18139 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18139 18155 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x5e34384e⟩], 14438⟩,
  ⟨[⟨1, 0x5e34384f⟩], 14438⟩,
  ⟨[⟨1, 0x5e343850⟩], 14438⟩,
  ⟨[⟨1, 0x5e343851⟩], 14438⟩,
  ⟨[⟨1, 0x5e3c3852⟩], 14439⟩,
  ⟨[⟨1, 0x5e3c3853⟩], 14439⟩,
  ⟨[⟨1, 0x5e3c3855⟩], 14439⟩,
  ⟨[⟨1, 0x5e3c3854⟩], 14439⟩,
  ⟨[⟨1, 0x5e443859⟩], 14440⟩,
  ⟨[⟨1, 0x5e443857⟩], 14440⟩,
  ⟨[⟨1, 0x5e443856⟩], 14440⟩,
  ⟨[⟨1, 0x5e443858⟩], 14440⟩,
  ⟨[⟨1, 0x5e4c385a⟩], 14441⟩,
  ⟨[⟨1, 0x5e4c385b⟩], 14441⟩,
  ⟨[⟨1, 0x5e4c385c⟩], 14441⟩,
  ⟨[⟨1, 0x5e4c385d⟩], 14441⟩]

private theorem payload3_pass : checkPacked original 18155 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18155 18171 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x5e543861⟩], 14442⟩,
  ⟨[⟨1, 0x5e543860⟩], 14442⟩,
  ⟨[⟨1, 0x5e54385e⟩], 14442⟩,
  ⟨[⟨1, 0x5e54385f⟩], 14442⟩,
  ⟨[⟨1, 0x5e5c3862⟩], 14443⟩,
  ⟨[⟨1, 0x5e5c3863⟩], 14443⟩,
  ⟨[⟨1, 0x5e5c3865⟩], 14443⟩,
  ⟨[⟨1, 0x5e5c3864⟩], 14443⟩,
  ⟨[⟨1, 0x5eac388e⟩], 14499⟩,
  ⟨[⟨1, 0x5ebc3896⟩], 14501⟩,
  ⟨[⟨1, 0x5ecc389e⟩], 14503⟩,
  ⟨[⟨1, 0x5ee438ad⟩], 14529⟩,
  ⟨[⟨1, 0x5ee438ac⟩], 14529⟩,
  ⟨[⟨1, 0x5ef438b4⟩], 14531⟩,
  ⟨[⟨1, 0x5ef438b5⟩], 14531⟩,
  ⟨[⟨1, 0x5f4c38e4⟩], 14588⟩]

private theorem payload4_pass : checkPacked original 18171 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18171 18187 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x5f4c38e7⟩], 14588⟩,
  ⟨[⟨1, 0x5f4c38e5⟩], 14588⟩,
  ⟨[⟨1, 0x5f4c38e6⟩], 14588⟩,
  ⟨[⟨1, 0x5f5438eb⟩], 14589⟩,
  ⟨[⟨1, 0x5f5438ea⟩], 14589⟩,
  ⟨[⟨1, 0x5f5438e8⟩], 14589⟩,
  ⟨[⟨1, 0x5f5438e9⟩], 14589⟩,
  ⟨[⟨1, 0x5f5c38ef⟩], 14590⟩,
  ⟨[⟨1, 0x5f5c38ee⟩], 14590⟩,
  ⟨[⟨1, 0x5f5c38ec⟩], 14590⟩,
  ⟨[⟨1, 0x5f5c38ed⟩], 14590⟩,
  ⟨[⟨1, 0x5f6438f3⟩], 14591⟩,
  ⟨[⟨1, 0x5f6438f2⟩], 14591⟩,
  ⟨[⟨1, 0x5f6438f0⟩], 14591⟩,
  ⟨[⟨1, 0x5f6438f1⟩], 14591⟩,
  ⟨[⟨1, 0x5f6c38f7⟩], 14592⟩]

private theorem payload5_pass : checkPacked original 18187 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18187 18203 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x5f6c38f6⟩], 14592⟩,
  ⟨[⟨1, 0x5f6c38f4⟩], 14592⟩,
  ⟨[⟨1, 0x5f6c38f5⟩], 14592⟩,
  ⟨[⟨1, 0x5f7438fb⟩], 14593⟩,
  ⟨[⟨1, 0x5f7438fa⟩], 14593⟩,
  ⟨[⟨1, 0x5f7438f8⟩], 14593⟩,
  ⟨[⟨1, 0x5f7438f9⟩], 14593⟩,
  ⟨[⟨1, 0x5f843902⟩], 14618⟩,
  ⟨[⟨1, 0x5f843905⟩], 14618⟩,
  ⟨[⟨1, 0x5f843904⟩], 14618⟩,
  ⟨[⟨1, 0x5f843903⟩], 14618⟩,
  ⟨[⟨1, 0x5f8c3908⟩], 14619⟩,
  ⟨[⟨1, 0x5f8c3906⟩], 14619⟩,
  ⟨[⟨1, 0x5f8c3909⟩], 14619⟩,
  ⟨[⟨1, 0x5f8c3907⟩], 14619⟩,
  ⟨[⟨1, 0x5f94390d⟩], 14620⟩]

private theorem payload6_pass : checkPacked original 18203 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18203 18219 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x5f94390b⟩], 14620⟩,
  ⟨[⟨1, 0x5f94390a⟩], 14620⟩,
  ⟨[⟨1, 0x5f94390c⟩], 14620⟩,
  ⟨[⟨1, 0x5f9c3910⟩], 14621⟩,
  ⟨[⟨1, 0x5f9c390e⟩], 14621⟩,
  ⟨[⟨1, 0x5f9c3911⟩], 14621⟩,
  ⟨[⟨1, 0x5f9c390f⟩], 14621⟩,
  ⟨[⟨1, 0x5fa43914⟩], 14622⟩,
  ⟨[⟨1, 0x5fa43915⟩], 14622⟩,
  ⟨[⟨1, 0x5fa43913⟩], 14622⟩,
  ⟨[⟨1, 0x5fa43912⟩], 14622⟩,
  ⟨[⟨1, 0x5fac3919⟩], 14623⟩,
  ⟨[⟨1, 0x5fac3916⟩], 14623⟩,
  ⟨[⟨1, 0x5fac3917⟩], 14623⟩,
  ⟨[⟨1, 0x5fac3918⟩], 14623⟩,
  ⟨[⟨1, 0x5fbc3922⟩], 14648⟩]

private theorem payload7_pass : checkPacked original 18219 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18219 18235 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18107 18235 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part001
