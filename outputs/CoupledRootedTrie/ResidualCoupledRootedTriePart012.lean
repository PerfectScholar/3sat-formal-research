import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part012

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x3fdc1f66⟩], 8053⟩,
  ⟨[⟨1, 0x3fe41f68⟩], 8054⟩,
  ⟨[⟨1, 0x3fe41f69⟩], 8054⟩,
  ⟨[⟨1, 0x3fe41f6a⟩], 8054⟩,
  ⟨[⟨1, 0x3fe41f67⟩], 8054⟩,
  ⟨[⟨1, 0x3fec1f6d⟩], 8055⟩,
  ⟨[⟨1, 0x3fec1f6c⟩], 8055⟩,
  ⟨[⟨1, 0x3fec1f6b⟩], 8055⟩,
  ⟨[⟨1, 0x3fec1f6e⟩], 8055⟩,
  ⟨[⟨1, 0x3ff41f70⟩], 8056⟩,
  ⟨[⟨1, 0x3ff41f71⟩], 8056⟩,
  ⟨[⟨1, 0x3ff41f72⟩], 8056⟩,
  ⟨[⟨1, 0x3ff41f6f⟩], 8056⟩,
  ⟨[⟨1, 0x40141f82⟩], 8083⟩,
  ⟨[⟨1, 0x40141f83⟩], 8083⟩,
  ⟨[⟨1, 0x40141f84⟩], 8083⟩]

private theorem payload0_pass : checkPacked original 17467 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17467 17483 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x40141f81⟩], 8083⟩,
  ⟨[⟨1, 0x401c1f87⟩], 8084⟩,
  ⟨[⟨1, 0x401c1f86⟩], 8084⟩,
  ⟨[⟨1, 0x401c1f88⟩], 8084⟩,
  ⟨[⟨1, 0x401c1f85⟩], 8084⟩,
  ⟨[⟨1, 0x40241f8a⟩], 8085⟩,
  ⟨[⟨1, 0x40241f8b⟩], 8085⟩,
  ⟨[⟨1, 0x40241f8c⟩], 8085⟩,
  ⟨[⟨1, 0x40241f89⟩], 8085⟩,
  ⟨[⟨1, 0x402c1f90⟩], 8086⟩,
  ⟨[⟨1, 0x402c1f8e⟩], 8086⟩,
  ⟨[⟨1, 0x402c1f8f⟩], 8086⟩,
  ⟨[⟨1, 0x402c1f8d⟩], 8086⟩,
  ⟨[⟨1, 0x411c200f⟩], 8231⟩,
  ⟨[⟨1, 0x411c2010⟩], 8231⟩,
  ⟨[⟨1, 0x411c2011⟩], 8231⟩]

private theorem payload1_pass : checkPacked original 17483 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17483 17499 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x411c2012⟩], 8231⟩,
  ⟨[⟨1, 0x412c2019⟩], 8233⟩,
  ⟨[⟨1, 0x412c2017⟩], 8233⟩,
  ⟨[⟨1, 0x412c2018⟩], 8233⟩,
  ⟨[⟨1, 0x412c201a⟩], 8233⟩,
  ⟨[⟨1, 0x4134201d⟩], 8234⟩,
  ⟨[⟨1, 0x4134201b⟩], 8234⟩,
  ⟨[⟨1, 0x4134201c⟩], 8234⟩,
  ⟨[⟨1, 0x4134201e⟩], 8234⟩,
  ⟨[⟨1, 0x413c201f⟩], 8235⟩,
  ⟨[⟨1, 0x413c2021⟩], 8235⟩,
  ⟨[⟨1, 0x413c2020⟩], 8235⟩,
  ⟨[⟨1, 0x413c2022⟩], 8235⟩,
  ⟨[⟨1, 0x41442023⟩], 8236⟩,
  ⟨[⟨1, 0x41442024⟩], 8236⟩,
  ⟨[⟨1, 0x41442025⟩], 8236⟩]

private theorem payload2_pass : checkPacked original 17499 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17499 17515 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x41442026⟩], 8236⟩,
  ⟨[⟨1, 0x41642035⟩], 8263⟩,
  ⟨[⟨1, 0x41642036⟩], 8263⟩,
  ⟨[⟨1, 0x41642037⟩], 8263⟩,
  ⟨[⟨1, 0x41642038⟩], 8263⟩,
  ⟨[⟨1, 0x416c203c⟩], 8264⟩,
  ⟨[⟨1, 0x416c203b⟩], 8264⟩,
  ⟨[⟨1, 0x416c2039⟩], 8264⟩,
  ⟨[⟨1, 0x416c203a⟩], 8264⟩,
  ⟨[⟨1, 0x4174203f⟩], 8265⟩,
  ⟨[⟨1, 0x4174203e⟩], 8265⟩,
  ⟨[⟨1, 0x4174203d⟩], 8265⟩,
  ⟨[⟨1, 0x41742040⟩], 8265⟩,
  ⟨[⟨1, 0x417c2043⟩], 8266⟩,
  ⟨[⟨1, 0x417c2041⟩], 8266⟩,
  ⟨[⟨1, 0x417c2042⟩], 8266⟩]

private theorem payload3_pass : checkPacked original 17515 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17515 17531 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x417c2044⟩], 8266⟩,
  ⟨[⟨1, 0x418c204d⟩], 8291⟩,
  ⟨[⟨1, 0x418c204b⟩], 8291⟩,
  ⟨[⟨1, 0x419c2054⟩], 8293⟩,
  ⟨[⟨1, 0x419c2056⟩], 8293⟩,
  ⟨[⟨1, 0x419c2055⟩], 8293⟩,
  ⟨[⟨1, 0x419c2053⟩], 8293⟩,
  ⟨[⟨1, 0x41a42059⟩], 8294⟩,
  ⟨[⟨1, 0x41a4205a⟩], 8294⟩,
  ⟨[⟨1, 0x41a42058⟩], 8294⟩,
  ⟨[⟨1, 0x41a42057⟩], 8294⟩,
  ⟨[⟨1, 0x41ac205c⟩], 8295⟩,
  ⟨[⟨1, 0x41ac205b⟩], 8295⟩,
  ⟨[⟨1, 0x41ac205e⟩], 8295⟩,
  ⟨[⟨1, 0x41ac205d⟩], 8295⟩,
  ⟨[⟨1, 0x41b42061⟩], 8296⟩]

private theorem payload4_pass : checkPacked original 17531 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17531 17547 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x41b42062⟩], 8296⟩,
  ⟨[⟨1, 0x41b4205f⟩], 8296⟩,
  ⟨[⟨1, 0x41b42060⟩], 8296⟩,
  ⟨[⟨1, 0x41d42074⟩], 8323⟩,
  ⟨[⟨1, 0x41d42073⟩], 8323⟩,
  ⟨[⟨1, 0x41d42072⟩], 8323⟩,
  ⟨[⟨1, 0x41d42071⟩], 8323⟩,
  ⟨[⟨1, 0x41dc2076⟩], 8324⟩,
  ⟨[⟨1, 0x41dc2078⟩], 8324⟩,
  ⟨[⟨1, 0x41dc2077⟩], 8324⟩,
  ⟨[⟨1, 0x41dc2075⟩], 8324⟩,
  ⟨[⟨1, 0x41e4207b⟩], 8325⟩,
  ⟨[⟨1, 0x41e4207c⟩], 8325⟩,
  ⟨[⟨1, 0x41e4207a⟩], 8325⟩,
  ⟨[⟨1, 0x41e42079⟩], 8325⟩,
  ⟨[⟨1, 0x41ec2080⟩], 8326⟩]

private theorem payload5_pass : checkPacked original 17547 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17547 17563 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x41ec207e⟩], 8326⟩,
  ⟨[⟨1, 0x41ec207f⟩], 8326⟩,
  ⟨[⟨1, 0x41ec207d⟩], 8326⟩,
  ⟨[⟨1, 0x42dc20ff⟩], 8471⟩,
  ⟨[⟨1, 0x42dc2100⟩], 8471⟩,
  ⟨[⟨1, 0x42dc2101⟩], 8471⟩,
  ⟨[⟨1, 0x42dc2102⟩], 8471⟩,
  ⟨[⟨1, 0x42e42103⟩], 8472⟩,
  ⟨[⟨1, 0x42e42104⟩], 8472⟩,
  ⟨[⟨1, 0x42e42105⟩], 8472⟩,
  ⟨[⟨1, 0x42e42106⟩], 8472⟩,
  ⟨[⟨1, 0x42ec2109⟩], 8473⟩,
  ⟨[⟨1, 0x42ec210a⟩], 8473⟩,
  ⟨[⟨1, 0x42ec2107⟩], 8473⟩,
  ⟨[⟨1, 0x42ec2108⟩], 8473⟩,
  ⟨[⟨1, 0x42f4210b⟩], 8474⟩]

private theorem payload6_pass : checkPacked original 17563 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17563 17579 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x42f4210d⟩], 8474⟩,
  ⟨[⟨1, 0x42f4210e⟩], 8474⟩,
  ⟨[⟨1, 0x42f4210c⟩], 8474⟩,
  ⟨[⟨1, 0x42fc210f⟩], 8475⟩,
  ⟨[⟨1, 0x42fc2112⟩], 8475⟩,
  ⟨[⟨1, 0x42fc2111⟩], 8475⟩,
  ⟨[⟨1, 0x42fc2110⟩], 8475⟩,
  ⟨[⟨1, 0x43042113⟩], 8476⟩,
  ⟨[⟨1, 0x43042115⟩], 8476⟩,
  ⟨[⟨1, 0x43042116⟩], 8476⟩,
  ⟨[⟨1, 0x43042114⟩], 8476⟩,
  ⟨[⟨1, 0x43142120⟩], 8501⟩,
  ⟨[⟨1, 0x43242125⟩], 8503⟩,
  ⟨[⟨1, 0x43242127⟩], 8503⟩,
  ⟨[⟨1, 0x43242128⟩], 8503⟩,
  ⟨[⟨1, 0x43242126⟩], 8503⟩]

private theorem payload7_pass : checkPacked original 17579 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17579 17595 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17467 17595 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part012
