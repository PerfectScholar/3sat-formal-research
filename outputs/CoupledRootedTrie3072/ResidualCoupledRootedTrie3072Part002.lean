import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part002

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x5fbc3923⟩], 14648⟩,
  ⟨[⟨1, 0x5fbc3921⟩], 14648⟩,
  ⟨[⟨1, 0x5fbc3920⟩], 14648⟩,
  ⟨[⟨1, 0x5fc43925⟩], 14649⟩,
  ⟨[⟨1, 0x5fc43926⟩], 14649⟩,
  ⟨[⟨1, 0x5fc43927⟩], 14649⟩,
  ⟨[⟨1, 0x5fc43924⟩], 14649⟩,
  ⟨[⟨1, 0x5fcc392b⟩], 14650⟩,
  ⟨[⟨1, 0x5fcc392a⟩], 14650⟩,
  ⟨[⟨1, 0x5fcc3928⟩], 14650⟩,
  ⟨[⟨1, 0x5fcc3929⟩], 14650⟩,
  ⟨[⟨1, 0x5fd4392d⟩], 14651⟩,
  ⟨[⟨1, 0x5fd4392e⟩], 14651⟩,
  ⟨[⟨1, 0x5fd4392f⟩], 14651⟩,
  ⟨[⟨1, 0x5fd4392c⟩], 14651⟩,
  ⟨[⟨1, 0x5fdc3931⟩], 14652⟩]

private theorem payload0_pass : checkPacked original 18235 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18235 18251 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x5fdc3932⟩], 14652⟩,
  ⟨[⟨1, 0x5fdc3933⟩], 14652⟩,
  ⟨[⟨1, 0x5fdc3930⟩], 14652⟩,
  ⟨[⟨1, 0x5fe43935⟩], 14653⟩,
  ⟨[⟨1, 0x5fe43936⟩], 14653⟩,
  ⟨[⟨1, 0x5fe43937⟩], 14653⟩,
  ⟨[⟨1, 0x5fe43934⟩], 14653⟩,
  ⟨[⟨1, 0x5ff43940⟩], 14678⟩,
  ⟨[⟨1, 0x5ff43941⟩], 14678⟩,
  ⟨[⟨1, 0x5ff4393f⟩], 14678⟩,
  ⟨[⟨1, 0x5ff4393e⟩], 14678⟩,
  ⟨[⟨1, 0x5ffc3942⟩], 14679⟩,
  ⟨[⟨1, 0x5ffc3943⟩], 14679⟩,
  ⟨[⟨1, 0x5ffc3945⟩], 14679⟩,
  ⟨[⟨1, 0x5ffc3944⟩], 14679⟩,
  ⟨[⟨1, 0x60043949⟩], 14680⟩]

private theorem payload1_pass : checkPacked original 18251 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18251 18267 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x60043946⟩], 14680⟩,
  ⟨[⟨1, 0x60043947⟩], 14680⟩,
  ⟨[⟨1, 0x60043948⟩], 14680⟩,
  ⟨[⟨1, 0x600c394a⟩], 14681⟩,
  ⟨[⟨1, 0x600c394c⟩], 14681⟩,
  ⟨[⟨1, 0x600c394d⟩], 14681⟩,
  ⟨[⟨1, 0x600c394b⟩], 14681⟩,
  ⟨[⟨1, 0x6014394f⟩], 14682⟩,
  ⟨[⟨1, 0x60143951⟩], 14682⟩,
  ⟨[⟨1, 0x60143950⟩], 14682⟩,
  ⟨[⟨1, 0x6014394e⟩], 14682⟩,
  ⟨[⟨1, 0x601c3955⟩], 14683⟩,
  ⟨[⟨1, 0x601c3954⟩], 14683⟩,
  ⟨[⟨1, 0x601c3953⟩], 14683⟩,
  ⟨[⟨1, 0x601c3952⟩], 14683⟩,
  ⟨[⟨1, 0x606c397e⟩], 14739⟩]

private theorem payload2_pass : checkPacked original 18267 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18267 18283 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x607c3986⟩], 14741⟩,
  ⟨[⟨1, 0x608c398e⟩], 14743⟩,
  ⟨[⟨1, 0x60ac39a0⟩], 14770⟩,
  ⟨[⟨1, 0x60b439a5⟩], 14771⟩,
  ⟨[⟨1, 0x60b439a4⟩], 14771⟩,
  ⟨[⟨1, 0x610c39d4⟩], 14828⟩,
  ⟨[⟨1, 0x610c39d7⟩], 14828⟩,
  ⟨[⟨1, 0x610c39d5⟩], 14828⟩,
  ⟨[⟨1, 0x610c39d6⟩], 14828⟩,
  ⟨[⟨1, 0x611439db⟩], 14829⟩,
  ⟨[⟨1, 0x611439d8⟩], 14829⟩,
  ⟨[⟨1, 0x611439da⟩], 14829⟩,
  ⟨[⟨1, 0x611439d9⟩], 14829⟩,
  ⟨[⟨1, 0x611c39dc⟩], 14830⟩,
  ⟨[⟨1, 0x611c39de⟩], 14830⟩,
  ⟨[⟨1, 0x611c39df⟩], 14830⟩]

private theorem payload3_pass : checkPacked original 18283 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18283 18299 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x611c39dd⟩], 14830⟩,
  ⟨[⟨1, 0x612439e3⟩], 14831⟩,
  ⟨[⟨1, 0x612439e0⟩], 14831⟩,
  ⟨[⟨1, 0x612439e2⟩], 14831⟩,
  ⟨[⟨1, 0x612439e1⟩], 14831⟩,
  ⟨[⟨1, 0x612c39e7⟩], 14832⟩,
  ⟨[⟨1, 0x612c39e4⟩], 14832⟩,
  ⟨[⟨1, 0x612c39e6⟩], 14832⟩,
  ⟨[⟨1, 0x612c39e5⟩], 14832⟩,
  ⟨[⟨1, 0x613439eb⟩], 14833⟩,
  ⟨[⟨1, 0x613439e8⟩], 14833⟩,
  ⟨[⟨1, 0x613439ea⟩], 14833⟩,
  ⟨[⟨1, 0x613439e9⟩], 14833⟩,
  ⟨[⟨1, 0x614439f2⟩], 14858⟩,
  ⟨[⟨1, 0x614439f5⟩], 14858⟩,
  ⟨[⟨1, 0x614439f4⟩], 14858⟩]

private theorem payload4_pass : checkPacked original 18299 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18299 18315 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x614439f3⟩], 14858⟩,
  ⟨[⟨1, 0x614c39f8⟩], 14859⟩,
  ⟨[⟨1, 0x614c39f6⟩], 14859⟩,
  ⟨[⟨1, 0x614c39f9⟩], 14859⟩,
  ⟨[⟨1, 0x614c39f7⟩], 14859⟩,
  ⟨[⟨1, 0x615439fd⟩], 14860⟩,
  ⟨[⟨1, 0x615439fc⟩], 14860⟩,
  ⟨[⟨1, 0x615439fb⟩], 14860⟩,
  ⟨[⟨1, 0x615439fa⟩], 14860⟩,
  ⟨[⟨1, 0x615c3a00⟩], 14861⟩,
  ⟨[⟨1, 0x615c39fe⟩], 14861⟩,
  ⟨[⟨1, 0x615c3a01⟩], 14861⟩,
  ⟨[⟨1, 0x615c39ff⟩], 14861⟩,
  ⟨[⟨1, 0x61643a05⟩], 14862⟩,
  ⟨[⟨1, 0x61643a02⟩], 14862⟩,
  ⟨[⟨1, 0x61643a03⟩], 14862⟩]

private theorem payload5_pass : checkPacked original 18315 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18315 18331 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x61643a04⟩], 14862⟩,
  ⟨[⟨1, 0x616c3a09⟩], 14863⟩,
  ⟨[⟨1, 0x616c3a08⟩], 14863⟩,
  ⟨[⟨1, 0x616c3a07⟩], 14863⟩,
  ⟨[⟨1, 0x616c3a06⟩], 14863⟩,
  ⟨[⟨1, 0x617c3a12⟩], 14888⟩,
  ⟨[⟨1, 0x617c3a13⟩], 14888⟩,
  ⟨[⟨1, 0x617c3a11⟩], 14888⟩,
  ⟨[⟨1, 0x617c3a10⟩], 14888⟩,
  ⟨[⟨1, 0x61843a15⟩], 14889⟩,
  ⟨[⟨1, 0x61843a14⟩], 14889⟩,
  ⟨[⟨1, 0x61843a16⟩], 14889⟩,
  ⟨[⟨1, 0x61843a17⟩], 14889⟩,
  ⟨[⟨1, 0x618c3a18⟩], 14890⟩,
  ⟨[⟨1, 0x618c3a19⟩], 14890⟩,
  ⟨[⟨1, 0x618c3a1a⟩], 14890⟩]

private theorem payload6_pass : checkPacked original 18331 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18331 18347 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x618c3a1b⟩], 14890⟩,
  ⟨[⟨1, 0x61943a1d⟩], 14891⟩,
  ⟨[⟨1, 0x61943a1c⟩], 14891⟩,
  ⟨[⟨1, 0x61943a1e⟩], 14891⟩,
  ⟨[⟨1, 0x61943a1f⟩], 14891⟩,
  ⟨[⟨1, 0x619c3a21⟩], 14892⟩,
  ⟨[⟨1, 0x619c3a20⟩], 14892⟩,
  ⟨[⟨1, 0x619c3a22⟩], 14892⟩,
  ⟨[⟨1, 0x619c3a23⟩], 14892⟩,
  ⟨[⟨1, 0x61a43a26⟩], 14893⟩,
  ⟨[⟨1, 0x61a43a27⟩], 14893⟩,
  ⟨[⟨1, 0x61a43a25⟩], 14893⟩,
  ⟨[⟨1, 0x61a43a24⟩], 14893⟩,
  ⟨[⟨1, 0x61b43a30⟩], 14918⟩,
  ⟨[⟨1, 0x61b43a31⟩], 14918⟩,
  ⟨[⟨1, 0x61b43a2f⟩], 14918⟩]

private theorem payload7_pass : checkPacked original 18347 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18347 18363 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18235 18363 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part002
