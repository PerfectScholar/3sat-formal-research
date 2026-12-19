import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part005

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x66e43cf5⟩], 15613⟩,
  ⟨[⟨1, 0x66e43cf7⟩], 15613⟩,
  ⟨[⟨1, 0x66fc3d05⟩], 15639⟩,
  ⟨[⟨1, 0x66fc3d03⟩], 15639⟩,
  ⟨[⟨1, 0x67043d09⟩], 15640⟩,
  ⟨[⟨1, 0x67043d07⟩], 15640⟩,
  ⟨[⟨1, 0x670c3d0b⟩], 15641⟩,
  ⟨[⟨1, 0x670c3d0d⟩], 15641⟩,
  ⟨[⟨1, 0x67143d11⟩], 15642⟩,
  ⟨[⟨1, 0x67143d0f⟩], 15642⟩,
  ⟨[⟨1, 0x671c3d13⟩], 15643⟩,
  ⟨[⟨1, 0x671c3d15⟩], 15643⟩,
  ⟨[⟨1, 0x676c3d3f⟩], 15699⟩,
  ⟨[⟨1, 0x676c3d41⟩], 15699⟩,
  ⟨[⟨1, 0x676c3d3e⟩], 15699⟩,
  ⟨[⟨1, 0x67743d45⟩], 15700⟩]

private theorem payload0_pass : checkPacked original 18619 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18619 18635 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x67743d43⟩], 15700⟩,
  ⟨[⟨1, 0x67743d44⟩], 15700⟩,
  ⟨[⟨1, 0x67743d42⟩], 15700⟩,
  ⟨[⟨1, 0x677c3d47⟩], 15701⟩,
  ⟨[⟨1, 0x677c3d49⟩], 15701⟩,
  ⟨[⟨1, 0x67843d4d⟩], 15702⟩,
  ⟨[⟨1, 0x67843d4b⟩], 15702⟩,
  ⟨[⟨1, 0x67843d4a⟩], 15702⟩,
  ⟨[⟨1, 0x678c3d51⟩], 15703⟩,
  ⟨[⟨1, 0x678c3d4f⟩], 15703⟩,
  ⟨[⟨1, 0x678c3d4e⟩], 15703⟩,
  ⟨[⟨1, 0x67a43d5f⟩], 15729⟩,
  ⟨[⟨1, 0x67a43d5d⟩], 15729⟩,
  ⟨[⟨1, 0x67ac3d63⟩], 15730⟩,
  ⟨[⟨1, 0x67ac3d61⟩], 15730⟩,
  ⟨[⟨1, 0x67ac3d60⟩], 15730⟩]

private theorem payload1_pass : checkPacked original 18635 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18635 18651 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x67b43d67⟩], 15731⟩,
  ⟨[⟨1, 0x67b43d65⟩], 15731⟩,
  ⟨[⟨1, 0x67b43d64⟩], 15731⟩,
  ⟨[⟨1, 0x67b43d66⟩], 15731⟩,
  ⟨[⟨1, 0x67bc3d6b⟩], 15732⟩,
  ⟨[⟨1, 0x67bc3d69⟩], 15732⟩,
  ⟨[⟨1, 0x67c43d6f⟩], 15733⟩,
  ⟨[⟨1, 0x67c43d6d⟩], 15733⟩,
  ⟨[⟨1, 0x67dc3d7b⟩], 15759⟩,
  ⟨[⟨1, 0x67dc3d7d⟩], 15759⟩,
  ⟨[⟨1, 0x67e43d81⟩], 15760⟩,
  ⟨[⟨1, 0x67e43d7f⟩], 15760⟩,
  ⟨[⟨1, 0x67ec3d83⟩], 15761⟩,
  ⟨[⟨1, 0x67ec3d85⟩], 15761⟩,
  ⟨[⟨1, 0x67f43d87⟩], 15762⟩,
  ⟨[⟨1, 0x67f43d89⟩], 15762⟩]

private theorem payload2_pass : checkPacked original 18651 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18651 18667 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x67fc3d8d⟩], 15763⟩,
  ⟨[⟨1, 0x67fc3d8a⟩], 15763⟩,
  ⟨[⟨1, 0x67fc3d8b⟩], 15763⟩,
  ⟨[⟨1, 0x68143d9b⟩], 15789⟩,
  ⟨[⟨1, 0x68143d99⟩], 15789⟩,
  ⟨[⟨1, 0x68143d98⟩], 15789⟩,
  ⟨[⟨1, 0x68143d9a⟩], 15789⟩,
  ⟨[⟨1, 0x681c3d9d⟩], 15790⟩,
  ⟨[⟨1, 0x681c3d9f⟩], 15790⟩,
  ⟨[⟨1, 0x681c3d9c⟩], 15790⟩,
  ⟨[⟨1, 0x68243da3⟩], 15791⟩,
  ⟨[⟨1, 0x68243da1⟩], 15791⟩,
  ⟨[⟨1, 0x68243da0⟩], 15791⟩,
  ⟨[⟨1, 0x68243da2⟩], 15791⟩,
  ⟨[⟨1, 0x682c3da7⟩], 15792⟩,
  ⟨[⟨1, 0x682c3da5⟩], 15792⟩]

private theorem payload3_pass : checkPacked original 18667 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18667 18683 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x68343dab⟩], 15793⟩,
  ⟨[⟨1, 0x68343da9⟩], 15793⟩,
  ⟨[⟨1, 0x684c3db7⟩], 15819⟩,
  ⟨[⟨1, 0x684c3db9⟩], 15819⟩,
  ⟨[⟨1, 0x68543dbd⟩], 15820⟩,
  ⟨[⟨1, 0x68543dbb⟩], 15820⟩,
  ⟨[⟨1, 0x685c3dbf⟩], 15821⟩,
  ⟨[⟨1, 0x685c3dc1⟩], 15821⟩,
  ⟨[⟨1, 0x68643dc5⟩], 15822⟩,
  ⟨[⟨1, 0x68643dc3⟩], 15822⟩,
  ⟨[⟨1, 0x686c3dc9⟩], 15823⟩,
  ⟨[⟨1, 0x686c3dc7⟩], 15823⟩,
  ⟨[⟨1, 0x68843dd5⟩], 15849⟩,
  ⟨[⟨1, 0x68843dd7⟩], 15849⟩,
  ⟨[⟨1, 0x688c3ddb⟩], 15850⟩,
  ⟨[⟨1, 0x688c3dd9⟩], 15850⟩]

private theorem payload4_pass : checkPacked original 18683 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18683 18699 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x68943ddd⟩], 15851⟩,
  ⟨[⟨1, 0x68943ddf⟩], 15851⟩,
  ⟨[⟨1, 0x689c3de1⟩], 15852⟩,
  ⟨[⟨1, 0x689c3de3⟩], 15852⟩,
  ⟨[⟨1, 0x68a43de5⟩], 15853⟩,
  ⟨[⟨1, 0x68a43de7⟩], 15853⟩,
  ⟨[⟨1, 0x68bc3df5⟩], 15879⟩,
  ⟨[⟨1, 0x68bc3df3⟩], 15879⟩,
  ⟨[⟨1, 0x68c43df9⟩], 15880⟩,
  ⟨[⟨1, 0x68c43df7⟩], 15880⟩,
  ⟨[⟨1, 0x68cc3dfb⟩], 15881⟩,
  ⟨[⟨1, 0x68cc3dfd⟩], 15881⟩,
  ⟨[⟨1, 0x68d43e01⟩], 15882⟩,
  ⟨[⟨1, 0x68d43dff⟩], 15882⟩,
  ⟨[⟨1, 0x68dc3e05⟩], 15883⟩,
  ⟨[⟨1, 0x68dc3e03⟩], 15883⟩]

private theorem payload5_pass : checkPacked original 18699 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18699 18715 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x308c0f7a⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f74⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f78⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f72⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f7c⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f70⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f7e⟩], 16325⟩,
  ⟨[⟨1, 0x308c0f76⟩], 16325⟩,
  ⟨[⟨1, 0x30940f8a⟩], 16326⟩,
  ⟨[⟨1, 0x30940f88⟩], 16326⟩,
  ⟨[⟨1, 0x30940f8c⟩], 16326⟩,
  ⟨[⟨1, 0x30940f80⟩], 16326⟩,
  ⟨[⟨1, 0x30940f82⟩], 16326⟩,
  ⟨[⟨1, 0x30940f84⟩], 16326⟩,
  ⟨[⟨1, 0x30940f86⟩], 16326⟩,
  ⟨[⟨1, 0x30940f8e⟩], 16326⟩]

private theorem payload6_pass : checkPacked original 18715 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18715 18731 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x309c0f90⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f98⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f92⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f94⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f96⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f9a⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f9c⟩], 16327⟩,
  ⟨[⟨1, 0x309c0f9e⟩], 16327⟩,
  ⟨[⟨1, 0x30a40faa⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fa8⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fac⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fa2⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fa0⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fa4⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fae⟩], 16328⟩,
  ⟨[⟨1, 0x30a40fa6⟩], 16328⟩]

private theorem payload7_pass : checkPacked original 18731 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18731 18747 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18619 18747 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part005
