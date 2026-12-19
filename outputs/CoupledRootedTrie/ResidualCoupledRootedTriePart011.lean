import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part011

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x3c641d89⟩], 7574⟩,
  ⟨[⟨1, 0x3c6c1d8c⟩], 7575⟩,
  ⟨[⟨1, 0x3c6c1d8e⟩], 7575⟩,
  ⟨[⟨1, 0x3c6c1d8b⟩], 7575⟩,
  ⟨[⟨1, 0x3c6c1d8d⟩], 7575⟩,
  ⟨[⟨1, 0x3c741d90⟩], 7576⟩,
  ⟨[⟨1, 0x3c741d92⟩], 7576⟩,
  ⟨[⟨1, 0x3c741d8f⟩], 7576⟩,
  ⟨[⟨1, 0x3c741d91⟩], 7576⟩,
  ⟨[⟨1, 0x3c941da1⟩], 7603⟩,
  ⟨[⟨1, 0x3c941da3⟩], 7603⟩,
  ⟨[⟨1, 0x3c941da4⟩], 7603⟩,
  ⟨[⟨1, 0x3c941da2⟩], 7603⟩,
  ⟨[⟨1, 0x3c9c1da7⟩], 7604⟩,
  ⟨[⟨1, 0x3c9c1da5⟩], 7604⟩,
  ⟨[⟨1, 0x3c9c1da6⟩], 7604⟩]

private theorem payload0_pass : checkPacked original 17339 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17339 17355 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x3c9c1da8⟩], 7604⟩,
  ⟨[⟨1, 0x3ca41da9⟩], 7605⟩,
  ⟨[⟨1, 0x3ca41dab⟩], 7605⟩,
  ⟨[⟨1, 0x3ca41dac⟩], 7605⟩,
  ⟨[⟨1, 0x3ca41daa⟩], 7605⟩,
  ⟨[⟨1, 0x3cac1db0⟩], 7606⟩,
  ⟨[⟨1, 0x3cac1daf⟩], 7606⟩,
  ⟨[⟨1, 0x3cac1dad⟩], 7606⟩,
  ⟨[⟨1, 0x3cac1dae⟩], 7606⟩,
  ⟨[⟨1, 0x3d9c1e30⟩], 7751⟩,
  ⟨[⟨1, 0x3d9c1e32⟩], 7751⟩,
  ⟨[⟨1, 0x3dac1e3a⟩], 7753⟩,
  ⟨[⟨1, 0x3dac1e39⟩], 7753⟩,
  ⟨[⟨1, 0x3dac1e38⟩], 7753⟩,
  ⟨[⟨1, 0x3dac1e37⟩], 7753⟩,
  ⟨[⟨1, 0x3db41e3e⟩], 7754⟩]

private theorem payload1_pass : checkPacked original 17355 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17355 17371 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x3db41e3d⟩], 7754⟩,
  ⟨[⟨1, 0x3db41e3b⟩], 7754⟩,
  ⟨[⟨1, 0x3db41e3c⟩], 7754⟩,
  ⟨[⟨1, 0x3dbc1e3f⟩], 7755⟩,
  ⟨[⟨1, 0x3dbc1e41⟩], 7755⟩,
  ⟨[⟨1, 0x3dbc1e40⟩], 7755⟩,
  ⟨[⟨1, 0x3dbc1e42⟩], 7755⟩,
  ⟨[⟨1, 0x3dc41e46⟩], 7756⟩,
  ⟨[⟨1, 0x3dc41e45⟩], 7756⟩,
  ⟨[⟨1, 0x3dc41e44⟩], 7756⟩,
  ⟨[⟨1, 0x3dc41e43⟩], 7756⟩,
  ⟨[⟨1, 0x3de41e55⟩], 7783⟩,
  ⟨[⟨1, 0x3de41e57⟩], 7783⟩,
  ⟨[⟨1, 0x3de41e56⟩], 7783⟩,
  ⟨[⟨1, 0x3de41e58⟩], 7783⟩,
  ⟨[⟨1, 0x3dec1e5b⟩], 7784⟩]

private theorem payload2_pass : checkPacked original 17371 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17371 17387 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x3dec1e59⟩], 7784⟩,
  ⟨[⟨1, 0x3dec1e5a⟩], 7784⟩,
  ⟨[⟨1, 0x3dec1e5c⟩], 7784⟩,
  ⟨[⟨1, 0x3df41e5f⟩], 7785⟩,
  ⟨[⟨1, 0x3df41e5d⟩], 7785⟩,
  ⟨[⟨1, 0x3df41e5e⟩], 7785⟩,
  ⟨[⟨1, 0x3df41e60⟩], 7785⟩,
  ⟨[⟨1, 0x3dfc1e63⟩], 7786⟩,
  ⟨[⟨1, 0x3dfc1e61⟩], 7786⟩,
  ⟨[⟨1, 0x3dfc1e64⟩], 7786⟩,
  ⟨[⟨1, 0x3dfc1e62⟩], 7786⟩,
  ⟨[⟨1, 0x3e1c1e74⟩], 7813⟩,
  ⟨[⟨1, 0x3e1c1e76⟩], 7813⟩,
  ⟨[⟨1, 0x3e1c1e73⟩], 7813⟩,
  ⟨[⟨1, 0x3e1c1e75⟩], 7813⟩,
  ⟨[⟨1, 0x3e241e7a⟩], 7814⟩]

private theorem payload3_pass : checkPacked original 17387 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17387 17403 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x3e241e78⟩], 7814⟩,
  ⟨[⟨1, 0x3e241e77⟩], 7814⟩,
  ⟨[⟨1, 0x3e241e79⟩], 7814⟩,
  ⟨[⟨1, 0x3e2c1e7c⟩], 7815⟩,
  ⟨[⟨1, 0x3e2c1e7e⟩], 7815⟩,
  ⟨[⟨1, 0x3e2c1e7b⟩], 7815⟩,
  ⟨[⟨1, 0x3e2c1e7d⟩], 7815⟩,
  ⟨[⟨1, 0x3e341e82⟩], 7816⟩,
  ⟨[⟨1, 0x3e341e80⟩], 7816⟩,
  ⟨[⟨1, 0x3e341e7f⟩], 7816⟩,
  ⟨[⟨1, 0x3e341e81⟩], 7816⟩,
  ⟨[⟨1, 0x3e541e91⟩], 7843⟩,
  ⟨[⟨1, 0x3e541e93⟩], 7843⟩,
  ⟨[⟨1, 0x3e541e94⟩], 7843⟩,
  ⟨[⟨1, 0x3e541e92⟩], 7843⟩,
  ⟨[⟨1, 0x3e5c1e97⟩], 7844⟩]

private theorem payload4_pass : checkPacked original 17403 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17403 17419 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x3e5c1e95⟩], 7844⟩,
  ⟨[⟨1, 0x3e5c1e96⟩], 7844⟩,
  ⟨[⟨1, 0x3e5c1e98⟩], 7844⟩,
  ⟨[⟨1, 0x3e641e99⟩], 7845⟩,
  ⟨[⟨1, 0x3e641e9b⟩], 7845⟩,
  ⟨[⟨1, 0x3e641e9c⟩], 7845⟩,
  ⟨[⟨1, 0x3e641e9a⟩], 7845⟩,
  ⟨[⟨1, 0x3e6c1ea0⟩], 7846⟩,
  ⟨[⟨1, 0x3e6c1e9d⟩], 7846⟩,
  ⟨[⟨1, 0x3e6c1e9e⟩], 7846⟩,
  ⟨[⟨1, 0x3e6c1e9f⟩], 7846⟩,
  ⟨[⟨1, 0x3f5c1f20⟩], 7991⟩,
  ⟨[⟨1, 0x3f6c1f29⟩], 7993⟩,
  ⟨[⟨1, 0x3f6c1f28⟩], 7993⟩,
  ⟨[⟨1, 0x3f6c1f27⟩], 7993⟩,
  ⟨[⟨1, 0x3f6c1f2a⟩], 7993⟩]

private theorem payload5_pass : checkPacked original 17419 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17419 17435 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x3f741f2b⟩], 7994⟩,
  ⟨[⟨1, 0x3f741f2c⟩], 7994⟩,
  ⟨[⟨1, 0x3f741f2d⟩], 7994⟩,
  ⟨[⟨1, 0x3f741f2e⟩], 7994⟩,
  ⟨[⟨1, 0x3f7c1f2f⟩], 7995⟩,
  ⟨[⟨1, 0x3f7c1f31⟩], 7995⟩,
  ⟨[⟨1, 0x3f7c1f30⟩], 7995⟩,
  ⟨[⟨1, 0x3f7c1f32⟩], 7995⟩,
  ⟨[⟨1, 0x3f841f34⟩], 7996⟩,
  ⟨[⟨1, 0x3f841f33⟩], 7996⟩,
  ⟨[⟨1, 0x3f841f35⟩], 7996⟩,
  ⟨[⟨1, 0x3f841f36⟩], 7996⟩,
  ⟨[⟨1, 0x3f941f3e⟩], 8021⟩,
  ⟨[⟨1, 0x3fa41f46⟩], 8023⟩,
  ⟨[⟨1, 0x3fa41f45⟩], 8023⟩,
  ⟨[⟨1, 0x3fa41f47⟩], 8023⟩]

private theorem payload6_pass : checkPacked original 17435 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17435 17451 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x3fa41f48⟩], 8023⟩,
  ⟨[⟨1, 0x3fac1f4a⟩], 8024⟩,
  ⟨[⟨1, 0x3fac1f49⟩], 8024⟩,
  ⟨[⟨1, 0x3fac1f4b⟩], 8024⟩,
  ⟨[⟨1, 0x3fac1f4c⟩], 8024⟩,
  ⟨[⟨1, 0x3fb41f4d⟩], 8025⟩,
  ⟨[⟨1, 0x3fb41f4e⟩], 8025⟩,
  ⟨[⟨1, 0x3fb41f4f⟩], 8025⟩,
  ⟨[⟨1, 0x3fb41f50⟩], 8025⟩,
  ⟨[⟨1, 0x3fbc1f52⟩], 8026⟩,
  ⟨[⟨1, 0x3fbc1f51⟩], 8026⟩,
  ⟨[⟨1, 0x3fbc1f53⟩], 8026⟩,
  ⟨[⟨1, 0x3fbc1f54⟩], 8026⟩,
  ⟨[⟨1, 0x3fdc1f64⟩], 8053⟩,
  ⟨[⟨1, 0x3fdc1f65⟩], 8053⟩,
  ⟨[⟨1, 0x3fdc1f63⟩], 8053⟩]

private theorem payload7_pass : checkPacked original 17451 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17451 17467 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17339 17467 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part011
