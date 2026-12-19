import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part004

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x643c3b8b⟩], 15252⟩,
  ⟨[⟨1, 0x643c3b89⟩], 15252⟩,
  ⟨[⟨1, 0x64443b8f⟩], 15253⟩,
  ⟨[⟨1, 0x64443b8d⟩], 15253⟩,
  ⟨[⟨1, 0x64443b8e⟩], 15253⟩,
  ⟨[⟨1, 0x645c3b9b⟩], 15279⟩,
  ⟨[⟨1, 0x645c3b9d⟩], 15279⟩,
  ⟨[⟨1, 0x64643b9f⟩], 15280⟩,
  ⟨[⟨1, 0x64643ba1⟩], 15280⟩,
  ⟨[⟨1, 0x646c3ba3⟩], 15281⟩,
  ⟨[⟨1, 0x646c3ba5⟩], 15281⟩,
  ⟨[⟨1, 0x64743ba9⟩], 15282⟩,
  ⟨[⟨1, 0x64743ba7⟩], 15282⟩,
  ⟨[⟨1, 0x647c3bad⟩], 15283⟩,
  ⟨[⟨1, 0x647c3bab⟩], 15283⟩,
  ⟨[⟨1, 0x64943bbb⟩], 15309⟩]

private theorem payload0_pass : checkPacked original 18491 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18491 18507 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x64943bb9⟩], 15309⟩,
  ⟨[⟨1, 0x649c3bbd⟩], 15310⟩,
  ⟨[⟨1, 0x649c3bbf⟩], 15310⟩,
  ⟨[⟨1, 0x64a43bc3⟩], 15311⟩,
  ⟨[⟨1, 0x64a43bc1⟩], 15311⟩,
  ⟨[⟨1, 0x64a43bc2⟩], 15311⟩,
  ⟨[⟨1, 0x64ac3bc7⟩], 15312⟩,
  ⟨[⟨1, 0x64ac3bc5⟩], 15312⟩,
  ⟨[⟨1, 0x64b43bc9⟩], 15313⟩,
  ⟨[⟨1, 0x64b43bcb⟩], 15313⟩,
  ⟨[⟨1, 0x64cc3bd9⟩], 15339⟩,
  ⟨[⟨1, 0x64cc3bd7⟩], 15339⟩,
  ⟨[⟨1, 0x64d43bdd⟩], 15340⟩,
  ⟨[⟨1, 0x64d43bdb⟩], 15340⟩,
  ⟨[⟨1, 0x64dc3be1⟩], 15341⟩,
  ⟨[⟨1, 0x64dc3bdf⟩], 15341⟩]

private theorem payload1_pass : checkPacked original 18507 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18507 18523 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x64e43be5⟩], 15342⟩,
  ⟨[⟨1, 0x64e43be3⟩], 15342⟩,
  ⟨[⟨1, 0x64ec3be9⟩], 15343⟩,
  ⟨[⟨1, 0x64ec3be7⟩], 15343⟩,
  ⟨[⟨1, 0x65043bf5⟩], 15369⟩,
  ⟨[⟨1, 0x65043bf7⟩], 15369⟩,
  ⟨[⟨1, 0x65043bf4⟩], 15369⟩,
  ⟨[⟨1, 0x650c3bfb⟩], 15370⟩,
  ⟨[⟨1, 0x650c3bf9⟩], 15370⟩,
  ⟨[⟨1, 0x650c3bf8⟩], 15370⟩,
  ⟨[⟨1, 0x65143bfd⟩], 15371⟩,
  ⟨[⟨1, 0x65143bff⟩], 15371⟩,
  ⟨[⟨1, 0x65143bfc⟩], 15371⟩,
  ⟨[⟨1, 0x651c3c01⟩], 15372⟩,
  ⟨[⟨1, 0x651c3c03⟩], 15372⟩,
  ⟨[⟨1, 0x65243c05⟩], 15373⟩]

private theorem payload2_pass : checkPacked original 18523 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18523 18539 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x65243c07⟩], 15373⟩,
  ⟨[⟨1, 0x653c3c13⟩], 15399⟩,
  ⟨[⟨1, 0x653c3c15⟩], 15399⟩,
  ⟨[⟨1, 0x65443c19⟩], 15400⟩,
  ⟨[⟨1, 0x65443c17⟩], 15400⟩,
  ⟨[⟨1, 0x654c3c1d⟩], 15401⟩,
  ⟨[⟨1, 0x654c3c1b⟩], 15401⟩,
  ⟨[⟨1, 0x65543c1f⟩], 15402⟩,
  ⟨[⟨1, 0x65543c21⟩], 15402⟩,
  ⟨[⟨1, 0x655c3c25⟩], 15403⟩,
  ⟨[⟨1, 0x655c3c23⟩], 15403⟩,
  ⟨[⟨1, 0x65ac3c51⟩], 15459⟩,
  ⟨[⟨1, 0x65ac3c4f⟩], 15459⟩,
  ⟨[⟨1, 0x65b43c55⟩], 15460⟩,
  ⟨[⟨1, 0x65b43c54⟩], 15460⟩,
  ⟨[⟨1, 0x65b43c53⟩], 15460⟩]

private theorem payload3_pass : checkPacked original 18539 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18539 18555 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x65b43c52⟩], 15460⟩,
  ⟨[⟨1, 0x65bc3c59⟩], 15461⟩,
  ⟨[⟨1, 0x65bc3c57⟩], 15461⟩,
  ⟨[⟨1, 0x65bc3c56⟩], 15461⟩,
  ⟨[⟨1, 0x65c43c5d⟩], 15462⟩,
  ⟨[⟨1, 0x65c43c5b⟩], 15462⟩,
  ⟨[⟨1, 0x65cc3c61⟩], 15463⟩,
  ⟨[⟨1, 0x65cc3c5f⟩], 15463⟩,
  ⟨[⟨1, 0x65cc3c5e⟩], 15463⟩,
  ⟨[⟨1, 0x65e43c6d⟩], 15489⟩,
  ⟨[⟨1, 0x65e43c6f⟩], 15489⟩,
  ⟨[⟨1, 0x65ec3c71⟩], 15490⟩,
  ⟨[⟨1, 0x65ec3c73⟩], 15490⟩,
  ⟨[⟨1, 0x65ec3c70⟩], 15490⟩,
  ⟨[⟨1, 0x65ec3c72⟩], 15490⟩,
  ⟨[⟨1, 0x65f43c75⟩], 15491⟩]

private theorem payload4_pass : checkPacked original 18555 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18555 18571 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x65f43c77⟩], 15491⟩,
  ⟨[⟨1, 0x65fc3c79⟩], 15492⟩,
  ⟨[⟨1, 0x65fc3c7b⟩], 15492⟩,
  ⟨[⟨1, 0x66043c7f⟩], 15493⟩,
  ⟨[⟨1, 0x66043c7d⟩], 15493⟩,
  ⟨[⟨1, 0x661c3c8b⟩], 15519⟩,
  ⟨[⟨1, 0x661c3c8d⟩], 15519⟩,
  ⟨[⟨1, 0x66243c8f⟩], 15520⟩,
  ⟨[⟨1, 0x66243c91⟩], 15520⟩,
  ⟨[⟨1, 0x662c3c93⟩], 15521⟩,
  ⟨[⟨1, 0x662c3c95⟩], 15521⟩,
  ⟨[⟨1, 0x66343c99⟩], 15522⟩,
  ⟨[⟨1, 0x66343c97⟩], 15522⟩,
  ⟨[⟨1, 0x663c3c9d⟩], 15523⟩,
  ⟨[⟨1, 0x663c3c9b⟩], 15523⟩,
  ⟨[⟨1, 0x66543cab⟩], 15549⟩]

private theorem payload5_pass : checkPacked original 18571 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18571 18587 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x66543ca8⟩], 15549⟩,
  ⟨[⟨1, 0x66543ca9⟩], 15549⟩,
  ⟨[⟨1, 0x66543caa⟩], 15549⟩,
  ⟨[⟨1, 0x665c3caf⟩], 15550⟩,
  ⟨[⟨1, 0x665c3cad⟩], 15550⟩,
  ⟨[⟨1, 0x665c3cac⟩], 15550⟩,
  ⟨[⟨1, 0x66643cb3⟩], 15551⟩,
  ⟨[⟨1, 0x66643cb1⟩], 15551⟩,
  ⟨[⟨1, 0x666c3cb7⟩], 15552⟩,
  ⟨[⟨1, 0x666c3cb4⟩], 15552⟩,
  ⟨[⟨1, 0x666c3cb5⟩], 15552⟩,
  ⟨[⟨1, 0x66743cbb⟩], 15553⟩,
  ⟨[⟨1, 0x66743cb9⟩], 15553⟩,
  ⟨[⟨1, 0x66743cb8⟩], 15553⟩,
  ⟨[⟨1, 0x668c3cc9⟩], 15579⟩,
  ⟨[⟨1, 0x668c3cc7⟩], 15579⟩]

private theorem payload6_pass : checkPacked original 18587 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18587 18603 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x66943ccd⟩], 15580⟩,
  ⟨[⟨1, 0x66943ccb⟩], 15580⟩,
  ⟨[⟨1, 0x669c3cd1⟩], 15581⟩,
  ⟨[⟨1, 0x669c3ccf⟩], 15581⟩,
  ⟨[⟨1, 0x66a43cd5⟩], 15582⟩,
  ⟨[⟨1, 0x66a43cd3⟩], 15582⟩,
  ⟨[⟨1, 0x66ac3cd9⟩], 15583⟩,
  ⟨[⟨1, 0x66ac3cd7⟩], 15583⟩,
  ⟨[⟨1, 0x66c43ce5⟩], 15609⟩,
  ⟨[⟨1, 0x66c43ce7⟩], 15609⟩,
  ⟨[⟨1, 0x66cc3ce9⟩], 15610⟩,
  ⟨[⟨1, 0x66cc3ceb⟩], 15610⟩,
  ⟨[⟨1, 0x66d43ced⟩], 15611⟩,
  ⟨[⟨1, 0x66d43cef⟩], 15611⟩,
  ⟨[⟨1, 0x66dc3cf1⟩], 15612⟩,
  ⟨[⟨1, 0x66dc3cf3⟩], 15612⟩]

private theorem payload7_pass : checkPacked original 18603 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18603 18619 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18491 18619 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part004
