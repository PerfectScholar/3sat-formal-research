import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part003

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x6040925⟩], 3048⟩,
  ⟨[⟨1, 0x6040925⟩], 3050⟩,
  ⟨[⟨1, 0x6040925⟩], 3051⟩,
  ⟨[⟨1, 0x6040925⟩], 3052⟩,
  ⟨[⟨1, 0x6040925⟩], 3053⟩,
  ⟨[⟨1, 0x6040925⟩], 3054⟩,
  ⟨[⟨1, 0x6040925⟩], 3055⟩,
  ⟨[⟨1, 0x6040925⟩], 3056⟩,
  ⟨[⟨1, 0x40924⟩], 3919⟩,
  ⟨[⟨1, 0x1040926⟩], 3935⟩,
  ⟨[⟨2, 0x18421fe2307c3fc3⟩], 4015⟩,
  ⟨[⟨2, 0x18421fe2307c3fc3⟩], 4016⟩,
  ⟨[⟨2, 0x18421fe2307c3fc3⟩], 4017⟩,
  ⟨[⟨2, 0x18421fe2307c3fc3⟩], 4018⟩,
  ⟨[⟨1, 0x40924⟩], 4151⟩,
  ⟨[⟨1, 0x1040926⟩], 4167⟩]

private theorem payload0_pass : checkPacked original 16315 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 16315 16331 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨2, 0x187a1fe530ec3fc9⟩], 4247⟩,
  ⟨[⟨2, 0x187a1fe530ec3fc9⟩], 4248⟩,
  ⟨[⟨2, 0x187a1fe530ec3fc9⟩], 4249⟩,
  ⟨[⟨2, 0x187a1fe530ec3fc9⟩], 4250⟩,
  ⟨[⟨1, 0x40924⟩], 4383⟩,
  ⟨[⟨1, 0x1040926⟩], 4399⟩,
  ⟨[⟨2, 0x18b21fe8315c3fcf⟩], 4479⟩,
  ⟨[⟨2, 0x18b21fe8315c3fcf⟩], 4480⟩,
  ⟨[⟨2, 0x18b21fe8315c3fcf⟩], 4481⟩,
  ⟨[⟨2, 0x18b21fe8315c3fcf⟩], 4482⟩,
  ⟨[⟨1, 0x40924⟩], 4615⟩,
  ⟨[⟨1, 0x1040926⟩], 4631⟩,
  ⟨[⟨2, 0x18ea1feb31cc3fd5⟩], 4711⟩,
  ⟨[⟨2, 0x18ea1feb31cc3fd5⟩], 4712⟩,
  ⟨[⟨2, 0x18ea1feb31cc3fd5⟩], 4713⟩,
  ⟨[⟨2, 0x18ea1feb31cc3fd5⟩], 4714⟩]

private theorem payload1_pass : checkPacked original 16331 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 16331 16347 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x40924⟩], 4847⟩,
  ⟨[⟨1, 0x1040926⟩], 4855⟩,
  ⟨[⟨2, 0x19221fee323c3fdb⟩], 4895⟩,
  ⟨[⟨1, 0x40924⟩], 5099⟩,
  ⟨[⟨1, 0x1040926⟩], 5107⟩,
  ⟨[⟨2, 0x19921fefb31c3fde⟩], 5147⟩,
  ⟨[⟨1, 0x40924⟩], 5351⟩,
  ⟨[⟨1, 0x1040926⟩], 5359⟩,
  ⟨[⟨2, 0x1a021ff133fc3fe1⟩], 5399⟩,
  ⟨[⟨1, 0x40924⟩], 5603⟩,
  ⟨[⟨1, 0x1040926⟩], 5611⟩,
  ⟨[⟨2, 0x1a721ff2b4dc3fe4⟩], 5651⟩,
  ⟨[⟨1, 0x40924⟩], 5855⟩,
  ⟨[⟨1, 0x1040926⟩], 5863⟩,
  ⟨[⟨2, 0x1ae21ff435bc3fe7⟩], 5903⟩,
  ⟨[⟨1, 0x40924⟩], 6107⟩]

private theorem payload2_pass : checkPacked original 16347 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 16347 16363 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x1040926⟩], 6115⟩,
  ⟨[⟨2, 0x1b521ff5b69c3fea⟩], 6155⟩,
  ⟨[⟨1, 0x40924⟩], 6359⟩,
  ⟨[⟨1, 0x1040926⟩], 6367⟩,
  ⟨[⟨2, 0x1bc21ff7377c3fed⟩], 6407⟩,
  ⟨[⟨1, 0x40924⟩], 6611⟩,
  ⟨[⟨1, 0x1040926⟩], 6619⟩,
  ⟨[⟨2, 0x1c321ff8b85c3ff0⟩], 6659⟩,
  ⟨[⟨1, 0x40924⟩], 6863⟩,
  ⟨[⟨1, 0x1040926⟩], 6871⟩,
  ⟨[⟨2, 0x1ca21ffa393c3ff3⟩], 6911⟩,
  ⟨[⟨1, 0x40924⟩], 7115⟩,
  ⟨[⟨1, 0x1040926⟩], 7123⟩,
  ⟨[⟨2, 0x1d121ffbba1c3ff6⟩], 7163⟩,
  ⟨[⟨1, 0x40924⟩], 7367⟩,
  ⟨[⟨1, 0x3afc3ff9⟩], 7391⟩]

private theorem payload3_pass : checkPacked original 16363 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 16363 16379 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x40924⟩], 7607⟩,
  ⟨[⟨1, 0x3cbc3ffb⟩], 7631⟩,
  ⟨[⟨1, 0x40924⟩], 7847⟩,
  ⟨[⟨1, 0x3e7c3ffd⟩], 7871⟩,
  ⟨[⟨1, 0x40924⟩], 8087⟩,
  ⟨[⟨1, 0x403c3fff⟩], 8111⟩,
  ⟨[⟨1, 0x40924⟩], 8327⟩,
  ⟨[⟨1, 0x41fc4001⟩], 8351⟩,
  ⟨[⟨1, 0x40924⟩], 8567⟩,
  ⟨[⟨1, 0x43bc4003⟩], 8591⟩,
  ⟨[⟨1, 0x40924⟩], 8807⟩,
  ⟨[⟨1, 0x457c4005⟩], 8831⟩,
  ⟨[⟨1, 0x40924⟩], 9047⟩,
  ⟨[⟨1, 0x473c4007⟩], 9071⟩,
  ⟨[⟨1, 0x40924⟩], 9287⟩,
  ⟨[⟨1, 0x48fc4009⟩], 9311⟩]

private theorem payload4_pass : checkPacked original 16379 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 16379 16395 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x40924⟩], 9527⟩,
  ⟨[⟨1, 0x4abc400b⟩], 9551⟩,
  ⟨[⟨20, 0x9560801923c1002a3982004457040068760800907c1000a01820003e703ffe79607ff8ebc0ffe9d081ffc39303ff570a07fe4ddc0ffbdb481ff635b03fe969a07fcccfc0ff8d9881ff032303fdd⟩], 9767⟩,
  ⟨[⟨10, 0x2558200648f0400a8e60801115c10019d081ffc39303ff570a07fe4ddc0ffbdb481ff635b03fe9⟩], 9768⟩,
  ⟨[⟨4, 0x95608018e840ffe1c981ffab8503ff2⟩], 9770⟩,
  ⟨[⟨4, 0x91e08014e840ffe1bb81ff7b6903fec⟩], 9772⟩,
  ⟨[⟨1, 0x3a103ff8⟩], 9774⟩,
  ⟨[⟨4, 0x8e608010e4c0ffd5bb81ff7b5b03fe9⟩], 9776⟩,
  ⟨[⟨1, 0x39303ff5⟩], 9778⟩,
  ⟨[⟨1, 0x37703fef⟩], 9780⟩,
  ⟨[⟨4, 0x8ae0800ce140ffc9b481ff635b03fe9⟩], 9784⟩,
  ⟨[⟨1, 0x38503ff2⟩], 9786⟩,
  ⟨[⟨1, 0x36903fec⟩], 9788⟩,
  ⟨[⟨1, 0x35b03fe9⟩], 9792⟩,
  ⟨[⟨1, 0x6040925⟩], 9804⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9901⟩]

private theorem payload5_pass : checkPacked original 16395 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 16395 16411 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x4c7c4019⟩], 9902⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9903⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9904⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9905⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9906⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9907⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9908⟩,
  ⟨[⟨1, 0x4c7c4019⟩], 9909⟩,
  ⟨[⟨1, 0x6040925⟩], 10036⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10132⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10133⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10134⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10135⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10136⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10137⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10138⟩]

private theorem payload6_pass : checkPacked original 16411 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 16411 16427 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x4cec4023⟩], 10139⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10140⟩,
  ⟨[⟨1, 0x4cec4023⟩], 10141⟩,
  ⟨[⟨1, 0x6040925⟩], 10268⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10364⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10365⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10366⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10367⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10368⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10369⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10370⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10371⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10372⟩,
  ⟨[⟨1, 0x4d5c402e⟩], 10373⟩,
  ⟨[⟨1, 0x6040925⟩], 10500⟩,
  ⟨[⟨1, 0x4dcc4039⟩], 10596⟩]

private theorem payload7_pass : checkPacked original 16427 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 16427 16443 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 16315 16443 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part003
