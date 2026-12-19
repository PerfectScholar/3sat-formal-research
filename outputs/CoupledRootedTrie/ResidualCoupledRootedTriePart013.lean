import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part013

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x432c212c⟩], 8504⟩,
  ⟨[⟨1, 0x432c2129⟩], 8504⟩,
  ⟨[⟨1, 0x432c212a⟩], 8504⟩,
  ⟨[⟨1, 0x432c212b⟩], 8504⟩,
  ⟨[⟨1, 0x4334212d⟩], 8505⟩,
  ⟨[⟨1, 0x4334212f⟩], 8505⟩,
  ⟨[⟨1, 0x43342130⟩], 8505⟩,
  ⟨[⟨1, 0x4334212e⟩], 8505⟩,
  ⟨[⟨1, 0x433c2131⟩], 8506⟩,
  ⟨[⟨1, 0x433c2133⟩], 8506⟩,
  ⟨[⟨1, 0x433c2134⟩], 8506⟩,
  ⟨[⟨1, 0x433c2132⟩], 8506⟩,
  ⟨[⟨1, 0x434c213b⟩], 8531⟩,
  ⟨[⟨1, 0x435c2144⟩], 8533⟩,
  ⟨[⟨1, 0x435c2143⟩], 8533⟩,
  ⟨[⟨1, 0x435c2145⟩], 8533⟩]

private theorem payload0_pass : checkPacked original 17595 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17595 17611 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x435c2146⟩], 8533⟩,
  ⟨[⟨1, 0x43642148⟩], 8534⟩,
  ⟨[⟨1, 0x43642147⟩], 8534⟩,
  ⟨[⟨1, 0x4364214a⟩], 8534⟩,
  ⟨[⟨1, 0x43642149⟩], 8534⟩,
  ⟨[⟨1, 0x436c214c⟩], 8535⟩,
  ⟨[⟨1, 0x436c214b⟩], 8535⟩,
  ⟨[⟨1, 0x436c214d⟩], 8535⟩,
  ⟨[⟨1, 0x436c214e⟩], 8535⟩,
  ⟨[⟨1, 0x4374214f⟩], 8536⟩,
  ⟨[⟨1, 0x43742150⟩], 8536⟩,
  ⟨[⟨1, 0x43742152⟩], 8536⟩,
  ⟨[⟨1, 0x43742151⟩], 8536⟩,
  ⟨[⟨1, 0x43842159⟩], 8561⟩,
  ⟨[⟨1, 0x43942162⟩], 8563⟩,
  ⟨[⟨1, 0x43942161⟩], 8563⟩]

private theorem payload1_pass : checkPacked original 17611 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17611 17627 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x43942164⟩], 8563⟩,
  ⟨[⟨1, 0x43942163⟩], 8563⟩,
  ⟨[⟨1, 0x439c2165⟩], 8564⟩,
  ⟨[⟨1, 0x439c2166⟩], 8564⟩,
  ⟨[⟨1, 0x439c2168⟩], 8564⟩,
  ⟨[⟨1, 0x439c2167⟩], 8564⟩,
  ⟨[⟨1, 0x43a4216a⟩], 8565⟩,
  ⟨[⟨1, 0x43a42169⟩], 8565⟩,
  ⟨[⟨1, 0x43a4216b⟩], 8565⟩,
  ⟨[⟨1, 0x43a4216c⟩], 8565⟩,
  ⟨[⟨1, 0x43ac2170⟩], 8566⟩,
  ⟨[⟨1, 0x43ac216d⟩], 8566⟩,
  ⟨[⟨1, 0x43ac216e⟩], 8566⟩,
  ⟨[⟨1, 0x43ac216f⟩], 8566⟩,
  ⟨[⟨1, 0x449c21f1⟩], 8711⟩,
  ⟨[⟨1, 0x44a421f3⟩], 8712⟩]

private theorem payload2_pass : checkPacked original 17627 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17627 17643 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x44a421f4⟩], 8712⟩,
  ⟨[⟨1, 0x44a421f5⟩], 8712⟩,
  ⟨[⟨1, 0x44a421f6⟩], 8712⟩,
  ⟨[⟨1, 0x44ac21fa⟩], 8713⟩,
  ⟨[⟨1, 0x44ac21f9⟩], 8713⟩,
  ⟨[⟨1, 0x44ac21f7⟩], 8713⟩,
  ⟨[⟨1, 0x44ac21f8⟩], 8713⟩,
  ⟨[⟨1, 0x44b421fe⟩], 8714⟩,
  ⟨[⟨1, 0x44b421fb⟩], 8714⟩,
  ⟨[⟨1, 0x44b421fd⟩], 8714⟩,
  ⟨[⟨1, 0x44b421fc⟩], 8714⟩,
  ⟨[⟨1, 0x44bc21ff⟩], 8715⟩,
  ⟨[⟨1, 0x44bc2202⟩], 8715⟩,
  ⟨[⟨1, 0x44bc2201⟩], 8715⟩,
  ⟨[⟨1, 0x44bc2200⟩], 8715⟩,
  ⟨[⟨1, 0x44c42205⟩], 8716⟩]

private theorem payload3_pass : checkPacked original 17643 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17643 17659 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x44c42203⟩], 8716⟩,
  ⟨[⟨1, 0x44c42206⟩], 8716⟩,
  ⟨[⟨1, 0x44c42204⟩], 8716⟩,
  ⟨[⟨1, 0x44d4220f⟩], 8741⟩,
  ⟨[⟨1, 0x44e42218⟩], 8743⟩,
  ⟨[⟨1, 0x44e42217⟩], 8743⟩,
  ⟨[⟨1, 0x44e42215⟩], 8743⟩,
  ⟨[⟨1, 0x44e42216⟩], 8743⟩,
  ⟨[⟨1, 0x44ec221b⟩], 8744⟩,
  ⟨[⟨1, 0x44ec2219⟩], 8744⟩,
  ⟨[⟨1, 0x44ec221c⟩], 8744⟩,
  ⟨[⟨1, 0x44ec221a⟩], 8744⟩,
  ⟨[⟨1, 0x44f4221d⟩], 8745⟩,
  ⟨[⟨1, 0x44f4221e⟩], 8745⟩,
  ⟨[⟨1, 0x44f4221f⟩], 8745⟩,
  ⟨[⟨1, 0x44f42220⟩], 8745⟩]

private theorem payload4_pass : checkPacked original 17659 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17659 17675 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x44fc2223⟩], 8746⟩,
  ⟨[⟨1, 0x44fc2221⟩], 8746⟩,
  ⟨[⟨1, 0x44fc2224⟩], 8746⟩,
  ⟨[⟨1, 0x44fc2222⟩], 8746⟩,
  ⟨[⟨1, 0x45142232⟩], 8772⟩,
  ⟨[⟨1, 0x451c2233⟩], 8773⟩,
  ⟨[⟨1, 0x451c2234⟩], 8773⟩,
  ⟨[⟨1, 0x451c2235⟩], 8773⟩,
  ⟨[⟨1, 0x451c2236⟩], 8773⟩,
  ⟨[⟨1, 0x45242237⟩], 8774⟩,
  ⟨[⟨1, 0x45242238⟩], 8774⟩,
  ⟨[⟨1, 0x4524223a⟩], 8774⟩,
  ⟨[⟨1, 0x45242239⟩], 8774⟩,
  ⟨[⟨1, 0x452c223c⟩], 8775⟩,
  ⟨[⟨1, 0x452c223b⟩], 8775⟩,
  ⟨[⟨1, 0x452c223d⟩], 8775⟩]

private theorem payload5_pass : checkPacked original 17675 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17675 17691 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x452c223e⟩], 8775⟩,
  ⟨[⟨1, 0x4534223f⟩], 8776⟩,
  ⟨[⟨1, 0x45342240⟩], 8776⟩,
  ⟨[⟨1, 0x45342242⟩], 8776⟩,
  ⟨[⟨1, 0x45342241⟩], 8776⟩,
  ⟨[⟨1, 0x45542251⟩], 8803⟩,
  ⟨[⟨1, 0x45542252⟩], 8803⟩,
  ⟨[⟨1, 0x45542254⟩], 8803⟩,
  ⟨[⟨1, 0x45542253⟩], 8803⟩,
  ⟨[⟨1, 0x455c2256⟩], 8804⟩,
  ⟨[⟨1, 0x455c2255⟩], 8804⟩,
  ⟨[⟨1, 0x455c2258⟩], 8804⟩,
  ⟨[⟨1, 0x455c2257⟩], 8804⟩,
  ⟨[⟨1, 0x45642259⟩], 8805⟩,
  ⟨[⟨1, 0x4564225b⟩], 8805⟩,
  ⟨[⟨1, 0x4564225a⟩], 8805⟩]

private theorem payload6_pass : checkPacked original 17691 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17691 17707 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x4564225c⟩], 8805⟩,
  ⟨[⟨1, 0x456c2260⟩], 8806⟩,
  ⟨[⟨1, 0x456c225d⟩], 8806⟩,
  ⟨[⟨1, 0x456c225e⟩], 8806⟩,
  ⟨[⟨1, 0x456c225f⟩], 8806⟩,
  ⟨[⟨1, 0x45b42286⟩], 8861⟩,
  ⟨[⟨1, 0x45b42285⟩], 8861⟩,
  ⟨[⟨1, 0x45b42287⟩], 8861⟩,
  ⟨[⟨1, 0x45bc2289⟩], 8862⟩,
  ⟨[⟨1, 0x45ec22a6⟩], 8891⟩,
  ⟨[⟨1, 0x45ec22a5⟩], 8891⟩,
  ⟨[⟨1, 0x45ec22a4⟩], 8891⟩,
  ⟨[⟨1, 0x45ec22a3⟩], 8891⟩,
  ⟨[⟨1, 0x465c22df⟩], 8951⟩,
  ⟨[⟨1, 0x465c22e0⟩], 8951⟩,
  ⟨[⟨1, 0x465c22e1⟩], 8951⟩]

private theorem payload7_pass : checkPacked original 17707 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17707 17723 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17595 17723 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part013
