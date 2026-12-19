import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part003

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x61b43a2e⟩], 14918⟩,
  ⟨[⟨1, 0x61bc3a32⟩], 14919⟩,
  ⟨[⟨1, 0x61bc3a35⟩], 14919⟩,
  ⟨[⟨1, 0x61bc3a34⟩], 14919⟩,
  ⟨[⟨1, 0x61bc3a33⟩], 14919⟩,
  ⟨[⟨1, 0x61c43a39⟩], 14920⟩,
  ⟨[⟨1, 0x61c43a36⟩], 14920⟩,
  ⟨[⟨1, 0x61c43a37⟩], 14920⟩,
  ⟨[⟨1, 0x61c43a38⟩], 14920⟩,
  ⟨[⟨1, 0x61cc3a3a⟩], 14921⟩,
  ⟨[⟨1, 0x61cc3a3c⟩], 14921⟩,
  ⟨[⟨1, 0x61cc3a3b⟩], 14921⟩,
  ⟨[⟨1, 0x61cc3a3d⟩], 14921⟩,
  ⟨[⟨1, 0x61d43a41⟩], 14922⟩,
  ⟨[⟨1, 0x61d43a40⟩], 14922⟩,
  ⟨[⟨1, 0x61d43a3e⟩], 14922⟩]

private theorem payload0_pass : checkPacked original 18363 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18363 18379 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x61d43a3f⟩], 14922⟩,
  ⟨[⟨1, 0x61dc3a43⟩], 14923⟩,
  ⟨[⟨1, 0x61dc3a45⟩], 14923⟩,
  ⟨[⟨1, 0x61dc3a44⟩], 14923⟩,
  ⟨[⟨1, 0x61dc3a42⟩], 14923⟩,
  ⟨[⟨1, 0x622c3a71⟩], 14979⟩,
  ⟨[⟨1, 0x622c3a6f⟩], 14979⟩,
  ⟨[⟨1, 0x62343a73⟩], 14980⟩,
  ⟨[⟨1, 0x62343a72⟩], 14980⟩,
  ⟨[⟨1, 0x62343a75⟩], 14980⟩,
  ⟨[⟨1, 0x623c3a79⟩], 14981⟩,
  ⟨[⟨1, 0x623c3a77⟩], 14981⟩,
  ⟨[⟨1, 0x623c3a76⟩], 14981⟩,
  ⟨[⟨1, 0x62443a7b⟩], 14982⟩,
  ⟨[⟨1, 0x62443a7d⟩], 14982⟩,
  ⟨[⟨1, 0x624c3a7f⟩], 14983⟩]

private theorem payload1_pass : checkPacked original 18379 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18379 18395 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x624c3a81⟩], 14983⟩,
  ⟨[⟨1, 0x624c3a80⟩], 14983⟩,
  ⟨[⟨1, 0x62643a8f⟩], 15009⟩,
  ⟨[⟨1, 0x62643a8c⟩], 15009⟩,
  ⟨[⟨1, 0x62643a8d⟩], 15009⟩,
  ⟨[⟨1, 0x626c3a91⟩], 15010⟩,
  ⟨[⟨1, 0x626c3a93⟩], 15010⟩,
  ⟨[⟨1, 0x62743a97⟩], 15011⟩,
  ⟨[⟨1, 0x62743a95⟩], 15011⟩,
  ⟨[⟨1, 0x62743a94⟩], 15011⟩,
  ⟨[⟨1, 0x627c3a9b⟩], 15012⟩,
  ⟨[⟨1, 0x627c3a99⟩], 15012⟩,
  ⟨[⟨1, 0x62843a9d⟩], 15013⟩,
  ⟨[⟨1, 0x62843a9f⟩], 15013⟩,
  ⟨[⟨1, 0x629c3aab⟩], 15039⟩,
  ⟨[⟨1, 0x629c3aad⟩], 15039⟩]

private theorem payload2_pass : checkPacked original 18395 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18395 18411 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x62a43aaf⟩], 15040⟩,
  ⟨[⟨1, 0x62a43ab1⟩], 15040⟩,
  ⟨[⟨1, 0x62ac3ab3⟩], 15041⟩,
  ⟨[⟨1, 0x62ac3ab5⟩], 15041⟩,
  ⟨[⟨1, 0x62b43ab9⟩], 15042⟩,
  ⟨[⟨1, 0x62b43ab7⟩], 15042⟩,
  ⟨[⟨1, 0x62bc3abb⟩], 15043⟩,
  ⟨[⟨1, 0x62bc3abd⟩], 15043⟩,
  ⟨[⟨1, 0x62bc3aba⟩], 15043⟩,
  ⟨[⟨1, 0x62d43ac9⟩], 15069⟩,
  ⟨[⟨1, 0x62d43acb⟩], 15069⟩,
  ⟨[⟨1, 0x62d43ac8⟩], 15069⟩,
  ⟨[⟨1, 0x62dc3acd⟩], 15070⟩,
  ⟨[⟨1, 0x62dc3acc⟩], 15070⟩,
  ⟨[⟨1, 0x62dc3acf⟩], 15070⟩,
  ⟨[⟨1, 0x62e43ad1⟩], 15071⟩]

private theorem payload3_pass : checkPacked original 18411 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18411 18427 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x62e43ad3⟩], 15071⟩,
  ⟨[⟨1, 0x62e43ad2⟩], 15071⟩,
  ⟨[⟨1, 0x62e43ad0⟩], 15071⟩,
  ⟨[⟨1, 0x62ec3ad7⟩], 15072⟩,
  ⟨[⟨1, 0x62ec3ad5⟩], 15072⟩,
  ⟨[⟨1, 0x62ec3ad4⟩], 15072⟩,
  ⟨[⟨1, 0x62f43ad9⟩], 15073⟩,
  ⟨[⟨1, 0x62f43adb⟩], 15073⟩,
  ⟨[⟨1, 0x630c3ae7⟩], 15099⟩,
  ⟨[⟨1, 0x630c3ae9⟩], 15099⟩,
  ⟨[⟨1, 0x63143aeb⟩], 15100⟩,
  ⟨[⟨1, 0x63143aea⟩], 15100⟩,
  ⟨[⟨1, 0x63143aed⟩], 15100⟩,
  ⟨[⟨1, 0x631c3aef⟩], 15101⟩,
  ⟨[⟨1, 0x631c3af1⟩], 15101⟩,
  ⟨[⟨1, 0x631c3aee⟩], 15101⟩]

private theorem payload4_pass : checkPacked original 18427 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18427 18443 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x63243af3⟩], 15102⟩,
  ⟨[⟨1, 0x63243af5⟩], 15102⟩,
  ⟨[⟨1, 0x632c3af9⟩], 15103⟩,
  ⟨[⟨1, 0x632c3af7⟩], 15103⟩,
  ⟨[⟨1, 0x63443b05⟩], 15129⟩,
  ⟨[⟨1, 0x63443b07⟩], 15129⟩,
  ⟨[⟨1, 0x63443b04⟩], 15129⟩,
  ⟨[⟨1, 0x634c3b09⟩], 15130⟩,
  ⟨[⟨1, 0x634c3b0b⟩], 15130⟩,
  ⟨[⟨1, 0x63543b0d⟩], 15131⟩,
  ⟨[⟨1, 0x63543b0f⟩], 15131⟩,
  ⟨[⟨1, 0x63543b0c⟩], 15131⟩,
  ⟨[⟨1, 0x635c3b13⟩], 15132⟩,
  ⟨[⟨1, 0x635c3b11⟩], 15132⟩,
  ⟨[⟨1, 0x63643b15⟩], 15133⟩,
  ⟨[⟨1, 0x63643b17⟩], 15133⟩]

private theorem payload5_pass : checkPacked original 18443 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18443 18459 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x637c3b23⟩], 15159⟩,
  ⟨[⟨1, 0x637c3b25⟩], 15159⟩,
  ⟨[⟨1, 0x63843b29⟩], 15160⟩,
  ⟨[⟨1, 0x63843b27⟩], 15160⟩,
  ⟨[⟨1, 0x638c3b2b⟩], 15161⟩,
  ⟨[⟨1, 0x638c3b2d⟩], 15161⟩,
  ⟨[⟨1, 0x63943b31⟩], 15162⟩,
  ⟨[⟨1, 0x63943b2f⟩], 15162⟩,
  ⟨[⟨1, 0x639c3b33⟩], 15163⟩,
  ⟨[⟨1, 0x639c3b35⟩], 15163⟩,
  ⟨[⟨1, 0x63ec3b61⟩], 15219⟩,
  ⟨[⟨1, 0x63ec3b5f⟩], 15219⟩,
  ⟨[⟨1, 0x63f43b63⟩], 15220⟩,
  ⟨[⟨1, 0x63f43b65⟩], 15220⟩,
  ⟨[⟨1, 0x63f43b64⟩], 15220⟩,
  ⟨[⟨1, 0x63f43b62⟩], 15220⟩]

private theorem payload6_pass : checkPacked original 18459 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18459 18475 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x63fc3b69⟩], 15221⟩,
  ⟨[⟨1, 0x63fc3b67⟩], 15221⟩,
  ⟨[⟨1, 0x64043b6d⟩], 15222⟩,
  ⟨[⟨1, 0x64043b6b⟩], 15222⟩,
  ⟨[⟨1, 0x640c3b71⟩], 15223⟩,
  ⟨[⟨1, 0x640c3b6f⟩], 15223⟩,
  ⟨[⟨1, 0x640c3b6e⟩], 15223⟩,
  ⟨[⟨1, 0x64243b7f⟩], 15249⟩,
  ⟨[⟨1, 0x64243b7d⟩], 15249⟩,
  ⟨[⟨1, 0x64243b7c⟩], 15249⟩,
  ⟨[⟨1, 0x642c3b83⟩], 15250⟩,
  ⟨[⟨1, 0x642c3b81⟩], 15250⟩,
  ⟨[⟨1, 0x642c3b80⟩], 15250⟩,
  ⟨[⟨1, 0x64343b87⟩], 15251⟩,
  ⟨[⟨1, 0x64343b85⟩], 15251⟩,
  ⟨[⟨1, 0x64343b84⟩], 15251⟩]

private theorem payload7_pass : checkPacked original 18475 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18475 18491 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18363 18491 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part003
