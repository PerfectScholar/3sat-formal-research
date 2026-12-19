import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part010

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x1a1c41cf⟩], 917⟩,
  ⟨[⟨1, 0x1b1c41d0⟩], 981⟩,
  ⟨[⟨1, 0x1b1c41d0⟩], 982⟩,
  ⟨[⟨1, 0x1b1c41d1⟩], 981⟩,
  ⟨[⟨1, 0x1b1c41d1⟩], 982⟩,
  ⟨[⟨1, 0x1c1c41d2⟩], 1046⟩,
  ⟨[⟨1, 0x1c1c41d2⟩], 1047⟩,
  ⟨[⟨1, 0x1c1c41d3⟩], 1046⟩,
  ⟨[⟨1, 0x1c1c41d3⟩], 1047⟩,
  ⟨[⟨1, 0x1d1c41d4⟩], 1111⟩,
  ⟨[⟨1, 0x1d1c41d4⟩], 1112⟩,
  ⟨[⟨1, 0x1d1c41d5⟩], 1111⟩,
  ⟨[⟨1, 0x1d1c41d5⟩], 1112⟩,
  ⟨[⟨1, 0x1e1c41d6⟩], 1177⟩,
  ⟨[⟨1, 0x1e1c41d6⟩], 1176⟩,
  ⟨[⟨1, 0x1e1c41d7⟩], 1177⟩]

private theorem payload0_pass : checkPacked original 17211 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17211 17227 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x1e1c41d7⟩], 1176⟩,
  ⟨[⟨1, 0x1f1c41d8⟩], 1242⟩,
  ⟨[⟨1, 0x1f1c41d8⟩], 1241⟩,
  ⟨[⟨1, 0x1f1c41d9⟩], 1242⟩,
  ⟨[⟨1, 0x1f1c41d9⟩], 1241⟩,
  ⟨[⟨1, 0x201c41da⟩], 1307⟩,
  ⟨[⟨1, 0x201c41da⟩], 1306⟩,
  ⟨[⟨1, 0x201c41db⟩], 1307⟩,
  ⟨[⟨1, 0x201c41db⟩], 1306⟩,
  ⟨[⟨1, 0x211c41dc⟩], 1372⟩,
  ⟨[⟨1, 0x211c41dc⟩], 1371⟩,
  ⟨[⟨1, 0x211c41dd⟩], 1372⟩,
  ⟨[⟨1, 0x211c41dd⟩], 1371⟩,
  ⟨[⟨1, 0x221c41de⟩], 1437⟩,
  ⟨[⟨1, 0x221c41de⟩], 1436⟩,
  ⟨[⟨1, 0x221c41df⟩], 1437⟩]

private theorem payload1_pass : checkPacked original 17227 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17227 17243 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x221c41df⟩], 1436⟩,
  ⟨[⟨1, 0x231c41e0⟩], 1502⟩,
  ⟨[⟨1, 0x231c41e0⟩], 1501⟩,
  ⟨[⟨1, 0x231c41e1⟩], 1502⟩,
  ⟨[⟨1, 0x231c41e1⟩], 1501⟩,
  ⟨[⟨1, 0x241c41e2⟩], 1566⟩,
  ⟨[⟨1, 0x241c41e2⟩], 1567⟩,
  ⟨[⟨1, 0x241c41e3⟩], 1566⟩,
  ⟨[⟨1, 0x241c41e3⟩], 1567⟩,
  ⟨[⟨1, 0x251c41e4⟩], 1631⟩,
  ⟨[⟨1, 0x251c41e4⟩], 1632⟩,
  ⟨[⟨1, 0x251c41e5⟩], 1631⟩,
  ⟨[⟨1, 0x251c41e5⟩], 1632⟩,
  ⟨[⟨1, 0x261c41e6⟩], 1696⟩,
  ⟨[⟨1, 0x261c41e6⟩], 1697⟩,
  ⟨[⟨1, 0x261c41e7⟩], 1696⟩]

private theorem payload2_pass : checkPacked original 17243 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17243 17259 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x261c41e7⟩], 1697⟩,
  ⟨[⟨1, 0x271c41e8⟩], 1761⟩,
  ⟨[⟨1, 0x271c41e8⟩], 1762⟩,
  ⟨[⟨1, 0x271c41e9⟩], 1761⟩,
  ⟨[⟨1, 0x271c41e9⟩], 1762⟩,
  ⟨[⟨1, 0x281c41ea⟩], 1826⟩,
  ⟨[⟨1, 0x281c41ea⟩], 1827⟩,
  ⟨[⟨1, 0x281c41eb⟩], 1826⟩,
  ⟨[⟨1, 0x281c41eb⟩], 1827⟩,
  ⟨[⟨1, 0x291c41ec⟩], 1891⟩,
  ⟨[⟨1, 0x291c41ec⟩], 1892⟩,
  ⟨[⟨1, 0x291c41ed⟩], 1891⟩,
  ⟨[⟨1, 0x291c41ed⟩], 1892⟩,
  ⟨[⟨1, 0x2a1c41ee⟩], 1957⟩,
  ⟨[⟨1, 0x2a1c41ee⟩], 1956⟩,
  ⟨[⟨1, 0x2a1c41ef⟩], 1957⟩]

private theorem payload3_pass : checkPacked original 17259 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17259 17275 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x2a1c41ef⟩], 1956⟩,
  ⟨[⟨1, 0x2b1c41f0⟩], 2022⟩,
  ⟨[⟨1, 0x2b1c41f0⟩], 2021⟩,
  ⟨[⟨1, 0x2b1c41f1⟩], 2022⟩,
  ⟨[⟨1, 0x2b1c41f1⟩], 2021⟩,
  ⟨[⟨1, 0x2c1c41f2⟩], 2087⟩,
  ⟨[⟨1, 0x2c1c41f2⟩], 2086⟩,
  ⟨[⟨1, 0x2c1c41f3⟩], 2087⟩,
  ⟨[⟨1, 0x2c1c41f3⟩], 2086⟩,
  ⟨[⟨1, 0x2d1c41f4⟩], 2152⟩,
  ⟨[⟨1, 0x2d1c41f4⟩], 2151⟩,
  ⟨[⟨1, 0x2d1c41f5⟩], 2152⟩,
  ⟨[⟨1, 0x2d1c41f5⟩], 2151⟩,
  ⟨[⟨1, 0x2e1c41f6⟩], 2217⟩,
  ⟨[⟨1, 0x2e1c41f6⟩], 2216⟩,
  ⟨[⟨1, 0x2e1c41f7⟩], 2217⟩]

private theorem payload4_pass : checkPacked original 17275 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17275 17291 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x2e1c41f7⟩], 2216⟩,
  ⟨[⟨1, 0x2f1c41f8⟩], 2282⟩,
  ⟨[⟨1, 0x2f1c41f8⟩], 2281⟩,
  ⟨[⟨1, 0x2f1c41f9⟩], 2282⟩,
  ⟨[⟨1, 0x2f1c41f9⟩], 2281⟩,
  ⟨[⟨1, 0x3bdc1d40⟩], 7511⟩,
  ⟨[⟨1, 0x3be41d44⟩], 7512⟩,
  ⟨[⟨1, 0x3bec1d48⟩], 7513⟩,
  ⟨[⟨1, 0x3bec1d49⟩], 7513⟩,
  ⟨[⟨1, 0x3bec1d4a⟩], 7513⟩,
  ⟨[⟨1, 0x3bec1d47⟩], 7513⟩,
  ⟨[⟨1, 0x3bf41d4d⟩], 7514⟩,
  ⟨[⟨1, 0x3bf41d4e⟩], 7514⟩,
  ⟨[⟨1, 0x3bf41d4b⟩], 7514⟩,
  ⟨[⟨1, 0x3bf41d4c⟩], 7514⟩,
  ⟨[⟨1, 0x3bfc1d4f⟩], 7515⟩]

private theorem payload5_pass : checkPacked original 17291 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17291 17307 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x3bfc1d51⟩], 7515⟩,
  ⟨[⟨1, 0x3bfc1d50⟩], 7515⟩,
  ⟨[⟨1, 0x3bfc1d52⟩], 7515⟩,
  ⟨[⟨1, 0x3c041d55⟩], 7516⟩,
  ⟨[⟨1, 0x3c041d56⟩], 7516⟩,
  ⟨[⟨1, 0x3c041d53⟩], 7516⟩,
  ⟨[⟨1, 0x3c041d54⟩], 7516⟩,
  ⟨[⟨1, 0x3c141d5f⟩], 7541⟩,
  ⟨[⟨1, 0x3c141d5d⟩], 7541⟩,
  ⟨[⟨1, 0x3c241d67⟩], 7543⟩,
  ⟨[⟨1, 0x3c241d65⟩], 7543⟩,
  ⟨[⟨1, 0x3c241d66⟩], 7543⟩,
  ⟨[⟨1, 0x3c241d68⟩], 7543⟩,
  ⟨[⟨1, 0x3c2c1d6b⟩], 7544⟩,
  ⟨[⟨1, 0x3c2c1d69⟩], 7544⟩,
  ⟨[⟨1, 0x3c2c1d6a⟩], 7544⟩]

private theorem payload6_pass : checkPacked original 17307 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17307 17323 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x3c2c1d6c⟩], 7544⟩,
  ⟨[⟨1, 0x3c341d6d⟩], 7545⟩,
  ⟨[⟨1, 0x3c341d6f⟩], 7545⟩,
  ⟨[⟨1, 0x3c341d70⟩], 7545⟩,
  ⟨[⟨1, 0x3c341d6e⟩], 7545⟩,
  ⟨[⟨1, 0x3c3c1d73⟩], 7546⟩,
  ⟨[⟨1, 0x3c3c1d71⟩], 7546⟩,
  ⟨[⟨1, 0x3c3c1d74⟩], 7546⟩,
  ⟨[⟨1, 0x3c3c1d72⟩], 7546⟩,
  ⟨[⟨1, 0x3c5c1d84⟩], 7573⟩,
  ⟨[⟨1, 0x3c5c1d86⟩], 7573⟩,
  ⟨[⟨1, 0x3c5c1d85⟩], 7573⟩,
  ⟨[⟨1, 0x3c5c1d83⟩], 7573⟩,
  ⟨[⟨1, 0x3c641d8a⟩], 7574⟩,
  ⟨[⟨1, 0x3c641d88⟩], 7574⟩,
  ⟨[⟨1, 0x3c641d87⟩], 7574⟩]

private theorem payload7_pass : checkPacked original 17323 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17323 17339 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17211 17339 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part010
