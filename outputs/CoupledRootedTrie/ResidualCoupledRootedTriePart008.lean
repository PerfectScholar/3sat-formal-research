import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part008

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x47bc239e⟩], 9133⟩,
  ⟨[⟨1, 0x47c423a0⟩], 9134⟩,
  ⟨[⟨1, 0x47c423a2⟩], 9134⟩,
  ⟨[⟨1, 0x47cc23a4⟩], 9135⟩,
  ⟨[⟨1, 0x47cc23a6⟩], 9135⟩,
  ⟨[⟨1, 0x47d423a8⟩], 9136⟩,
  ⟨[⟨1, 0x47d423aa⟩], 9136⟩,
  ⟨[⟨1, 0x47f423ba⟩], 9163⟩,
  ⟨[⟨1, 0x47f423bc⟩], 9163⟩,
  ⟨[⟨1, 0x47fc23be⟩], 9164⟩,
  ⟨[⟨1, 0x47fc23c0⟩], 9164⟩,
  ⟨[⟨1, 0x480423c2⟩], 9165⟩,
  ⟨[⟨1, 0x480423c4⟩], 9165⟩,
  ⟨[⟨1, 0x480c23c6⟩], 9166⟩,
  ⟨[⟨1, 0x480c23c8⟩], 9166⟩,
  ⟨[⟨1, 0x482c23da⟩], 9193⟩]

private theorem payload0_pass : checkPacked original 16955 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 16955 16971 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x482c23d8⟩], 9193⟩,
  ⟨[⟨1, 0x483423de⟩], 9194⟩,
  ⟨[⟨1, 0x483423dc⟩], 9194⟩,
  ⟨[⟨1, 0x483c23e2⟩], 9195⟩,
  ⟨[⟨1, 0x483c23e0⟩], 9195⟩,
  ⟨[⟨1, 0x484423e6⟩], 9196⟩,
  ⟨[⟨1, 0x484423e4⟩], 9196⟩,
  ⟨[⟨1, 0x486423f8⟩], 9223⟩,
  ⟨[⟨1, 0x486423f6⟩], 9223⟩,
  ⟨[⟨1, 0x486c23fc⟩], 9224⟩,
  ⟨[⟨1, 0x486c23fa⟩], 9224⟩,
  ⟨[⟨1, 0x48742400⟩], 9225⟩,
  ⟨[⟨1, 0x487423fe⟩], 9225⟩,
  ⟨[⟨1, 0x487c2404⟩], 9226⟩,
  ⟨[⟨1, 0x487c2402⟩], 9226⟩,
  ⟨[⟨1, 0x489c2414⟩], 9253⟩]

private theorem payload1_pass : checkPacked original 16971 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 16971 16987 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x489c2416⟩], 9253⟩,
  ⟨[⟨1, 0x48a42418⟩], 9254⟩,
  ⟨[⟨1, 0x48a4241a⟩], 9254⟩,
  ⟨[⟨1, 0x48ac241c⟩], 9255⟩,
  ⟨[⟨1, 0x48ac241e⟩], 9255⟩,
  ⟨[⟨1, 0x48b42420⟩], 9256⟩,
  ⟨[⟨1, 0x48b42422⟩], 9256⟩,
  ⟨[⟨1, 0x48d42432⟩], 9283⟩,
  ⟨[⟨1, 0x48d42434⟩], 9283⟩,
  ⟨[⟨1, 0x48dc2436⟩], 9284⟩,
  ⟨[⟨1, 0x48dc2438⟩], 9284⟩,
  ⟨[⟨1, 0x48e4243a⟩], 9285⟩,
  ⟨[⟨1, 0x48e4243c⟩], 9285⟩,
  ⟨[⟨1, 0x48ec2440⟩], 9286⟩,
  ⟨[⟨1, 0x48ec243e⟩], 9286⟩,
  ⟨[⟨1, 0x49442470⟩], 9343⟩]

private theorem payload2_pass : checkPacked original 16987 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 16987 17003 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x4944246e⟩], 9343⟩,
  ⟨[⟨1, 0x494c2474⟩], 9344⟩,
  ⟨[⟨1, 0x494c2472⟩], 9344⟩,
  ⟨[⟨1, 0x49542476⟩], 9345⟩,
  ⟨[⟨1, 0x49542478⟩], 9345⟩,
  ⟨[⟨1, 0x495c247c⟩], 9346⟩,
  ⟨[⟨1, 0x495c247a⟩], 9346⟩,
  ⟨[⟨1, 0x497c248c⟩], 9373⟩,
  ⟨[⟨1, 0x497c248e⟩], 9373⟩,
  ⟨[⟨1, 0x49842490⟩], 9374⟩,
  ⟨[⟨1, 0x49842492⟩], 9374⟩,
  ⟨[⟨1, 0x498c2494⟩], 9375⟩,
  ⟨[⟨1, 0x498c2496⟩], 9375⟩,
  ⟨[⟨1, 0x49942498⟩], 9376⟩,
  ⟨[⟨1, 0x4994249a⟩], 9376⟩,
  ⟨[⟨1, 0x49b424aa⟩], 9403⟩]

private theorem payload3_pass : checkPacked original 17003 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17003 17019 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x49b424ac⟩], 9403⟩,
  ⟨[⟨1, 0x49bc24ae⟩], 9404⟩,
  ⟨[⟨1, 0x49bc24b0⟩], 9404⟩,
  ⟨[⟨1, 0x49c424b2⟩], 9405⟩,
  ⟨[⟨1, 0x49c424b4⟩], 9405⟩,
  ⟨[⟨1, 0x49cc24b6⟩], 9406⟩,
  ⟨[⟨1, 0x49cc24b8⟩], 9406⟩,
  ⟨[⟨1, 0x49ec24ca⟩], 9433⟩,
  ⟨[⟨1, 0x49ec24c8⟩], 9433⟩,
  ⟨[⟨1, 0x49f424ce⟩], 9434⟩,
  ⟨[⟨1, 0x49f424cc⟩], 9434⟩,
  ⟨[⟨1, 0x49fc24d2⟩], 9435⟩,
  ⟨[⟨1, 0x49fc24d0⟩], 9435⟩,
  ⟨[⟨1, 0x4a0424d6⟩], 9436⟩,
  ⟨[⟨1, 0x4a0424d4⟩], 9436⟩,
  ⟨[⟨1, 0x4a2424e8⟩], 9463⟩]

private theorem payload4_pass : checkPacked original 17019 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17019 17035 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x4a2424e6⟩], 9463⟩,
  ⟨[⟨1, 0x4a2c24ec⟩], 9464⟩,
  ⟨[⟨1, 0x4a2c24ea⟩], 9464⟩,
  ⟨[⟨1, 0x4a3424f0⟩], 9465⟩,
  ⟨[⟨1, 0x4a3424ee⟩], 9465⟩,
  ⟨[⟨1, 0x4a3c24f4⟩], 9466⟩,
  ⟨[⟨1, 0x4a3c24f2⟩], 9466⟩,
  ⟨[⟨1, 0x4a5c2504⟩], 9493⟩,
  ⟨[⟨1, 0x4a5c2506⟩], 9493⟩,
  ⟨[⟨1, 0x4a642508⟩], 9494⟩,
  ⟨[⟨1, 0x4a64250a⟩], 9494⟩,
  ⟨[⟨1, 0x4a6c250c⟩], 9495⟩,
  ⟨[⟨1, 0x4a6c250e⟩], 9495⟩,
  ⟨[⟨1, 0x4a742510⟩], 9496⟩,
  ⟨[⟨1, 0x4a742512⟩], 9496⟩,
  ⟨[⟨1, 0x4a942522⟩], 9523⟩]

private theorem payload5_pass : checkPacked original 17035 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17035 17051 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x4a942524⟩], 9523⟩,
  ⟨[⟨1, 0x4a9c2526⟩], 9524⟩,
  ⟨[⟨1, 0x4a9c2528⟩], 9524⟩,
  ⟨[⟨1, 0x4aa4252a⟩], 9525⟩,
  ⟨[⟨1, 0x4aa4252c⟩], 9525⟩,
  ⟨[⟨1, 0x4aac2530⟩], 9526⟩,
  ⟨[⟨1, 0x4aac252e⟩], 9526⟩,
  ⟨[⟨1, 0x4b04255e⟩], 9583⟩,
  ⟨[⟨1, 0x4b042560⟩], 9583⟩,
  ⟨[⟨1, 0x4b0c2562⟩], 9584⟩,
  ⟨[⟨1, 0x4b0c2564⟩], 9584⟩,
  ⟨[⟨1, 0x4b142566⟩], 9585⟩,
  ⟨[⟨1, 0x4b142568⟩], 9585⟩,
  ⟨[⟨1, 0x4b1c256a⟩], 9586⟩,
  ⟨[⟨1, 0x4b1c256c⟩], 9586⟩,
  ⟨[⟨1, 0x4b3c257c⟩], 9613⟩]

private theorem payload6_pass : checkPacked original 17051 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17051 17067 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x4b3c257e⟩], 9613⟩,
  ⟨[⟨1, 0x4b442580⟩], 9614⟩,
  ⟨[⟨1, 0x4b442582⟩], 9614⟩,
  ⟨[⟨1, 0x4b4c2586⟩], 9615⟩,
  ⟨[⟨1, 0x4b4c2584⟩], 9615⟩,
  ⟨[⟨1, 0x4b542588⟩], 9616⟩,
  ⟨[⟨1, 0x4b54258a⟩], 9616⟩,
  ⟨[⟨1, 0x4b74259a⟩], 9643⟩,
  ⟨[⟨1, 0x4b74259c⟩], 9643⟩,
  ⟨[⟨1, 0x4b7c25a0⟩], 9644⟩,
  ⟨[⟨1, 0x4b7c259e⟩], 9644⟩,
  ⟨[⟨1, 0x4b8425a2⟩], 9645⟩,
  ⟨[⟨1, 0x4b8425a4⟩], 9645⟩,
  ⟨[⟨1, 0x4b8c25a6⟩], 9646⟩,
  ⟨[⟨1, 0x4b8c25a8⟩], 9646⟩,
  ⟨[⟨1, 0x4bac25ba⟩], 9673⟩]

private theorem payload7_pass : checkPacked original 17067 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17067 17083 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 16955 17083 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part008
