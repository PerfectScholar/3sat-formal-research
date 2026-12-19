import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part007

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x50942cf4⟩], 16480⟩,
  ⟨[⟨1, 0x51542dd3⟩], 16482⟩,
  ⟨[⟨1, 0x515c2ddc⟩], 16483⟩,
  ⟨[⟨1, 0x515c2dd8⟩], 16483⟩,
  ⟨[⟨1, 0x51642de0⟩], 16484⟩,
  ⟨[⟨1, 0x51642de5⟩], 16484⟩,
  ⟨[⟨1, 0x51642de4⟩], 16484⟩,
  ⟨[⟨1, 0x516c2de8⟩], 16485⟩,
  ⟨[⟨1, 0x51742df1⟩], 16486⟩,
  ⟨[⟨1, 0x51742df0⟩], 16486⟩,
  ⟨[⟨1, 0x52342ed3⟩], 16488⟩,
  ⟨[⟨1, 0x52342ecf⟩], 16488⟩,
  ⟨[⟨1, 0x52342ed1⟩], 16488⟩,
  ⟨[⟨1, 0x52342ecc⟩], 16488⟩,
  ⟨[⟨1, 0x52342ecd⟩], 16488⟩,
  ⟨[⟨1, 0x52342ece⟩], 16488⟩]

private theorem payload0_pass : checkPacked original 18875 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18875 18891 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x52342ed0⟩], 16488⟩,
  ⟨[⟨1, 0x52342ed2⟩], 16488⟩,
  ⟨[⟨1, 0x523c2ed7⟩], 16489⟩,
  ⟨[⟨1, 0x523c2ed5⟩], 16489⟩,
  ⟨[⟨1, 0x523c2ed4⟩], 16489⟩,
  ⟨[⟨1, 0x523c2ed8⟩], 16489⟩,
  ⟨[⟨1, 0x523c2ed9⟩], 16489⟩,
  ⟨[⟨1, 0x523c2eda⟩], 16489⟩,
  ⟨[⟨1, 0x523c2edb⟩], 16489⟩,
  ⟨[⟨1, 0x52442ee3⟩], 16490⟩,
  ⟨[⟨1, 0x52442edf⟩], 16490⟩,
  ⟨[⟨1, 0x52442ee1⟩], 16490⟩,
  ⟨[⟨1, 0x52442edd⟩], 16490⟩,
  ⟨[⟨1, 0x52442edc⟩], 16490⟩,
  ⟨[⟨1, 0x52442ede⟩], 16490⟩,
  ⟨[⟨1, 0x52442ee0⟩], 16490⟩]

private theorem payload1_pass : checkPacked original 18891 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18891 18907 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x52442ee2⟩], 16490⟩,
  ⟨[⟨1, 0x524c2ee7⟩], 16491⟩,
  ⟨[⟨1, 0x524c2eeb⟩], 16491⟩,
  ⟨[⟨1, 0x524c2ee5⟩], 16491⟩,
  ⟨[⟨1, 0x524c2ee9⟩], 16491⟩,
  ⟨[⟨1, 0x524c2ee4⟩], 16491⟩,
  ⟨[⟨1, 0x524c2eea⟩], 16491⟩,
  ⟨[⟨1, 0x524c2ee8⟩], 16491⟩,
  ⟨[⟨1, 0x524c2ee6⟩], 16491⟩,
  ⟨[⟨1, 0x52542eef⟩], 16492⟩,
  ⟨[⟨1, 0x52542ef3⟩], 16492⟩,
  ⟨[⟨1, 0x52542eed⟩], 16492⟩,
  ⟨[⟨1, 0x52542ef1⟩], 16492⟩,
  ⟨[⟨1, 0x52542ef2⟩], 16492⟩,
  ⟨[⟨1, 0x52542ef0⟩], 16492⟩,
  ⟨[⟨1, 0x52542eee⟩], 16492⟩]

private theorem payload2_pass : checkPacked original 18907 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18907 18923 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x52542eec⟩], 16492⟩,
  ⟨[⟨1, 0x53142fcf⟩], 16494⟩,
  ⟨[⟨1, 0x53142fcd⟩], 16494⟩,
  ⟨[⟨1, 0x53142fc9⟩], 16494⟩,
  ⟨[⟨1, 0x53142fcb⟩], 16494⟩,
  ⟨[⟨1, 0x53142fce⟩], 16494⟩,
  ⟨[⟨1, 0x531c2fd0⟩], 16495⟩,
  ⟨[⟨1, 0x531c2fd1⟩], 16495⟩,
  ⟨[⟨1, 0x531c2fd3⟩], 16495⟩,
  ⟨[⟨1, 0x531c2fd5⟩], 16495⟩,
  ⟨[⟨1, 0x531c2fd7⟩], 16495⟩,
  ⟨[⟨1, 0x53242fdf⟩], 16496⟩,
  ⟨[⟨1, 0x53242fdd⟩], 16496⟩,
  ⟨[⟨1, 0x53242fd9⟩], 16496⟩,
  ⟨[⟨1, 0x53242fdb⟩], 16496⟩,
  ⟨[⟨1, 0x53242fd8⟩], 16496⟩]

private theorem payload3_pass : checkPacked original 18923 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18923 18939 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x53242fda⟩], 16496⟩,
  ⟨[⟨1, 0x53242fdc⟩], 16496⟩,
  ⟨[⟨1, 0x53242fde⟩], 16496⟩,
  ⟨[⟨1, 0x532c2fe1⟩], 16497⟩,
  ⟨[⟨1, 0x532c2fe7⟩], 16497⟩,
  ⟨[⟨1, 0x532c2fe3⟩], 16497⟩,
  ⟨[⟨1, 0x532c2fe5⟩], 16497⟩,
  ⟨[⟨1, 0x532c2fe0⟩], 16497⟩,
  ⟨[⟨1, 0x53342fe8⟩], 16498⟩,
  ⟨[⟨1, 0x53342fe9⟩], 16498⟩,
  ⟨[⟨1, 0x53342fea⟩], 16498⟩,
  ⟨[⟨1, 0x53342feb⟩], 16498⟩,
  ⟨[⟨1, 0x53342fec⟩], 16498⟩,
  ⟨[⟨1, 0x53342fed⟩], 16498⟩,
  ⟨[⟨1, 0x53342fee⟩], 16498⟩,
  ⟨[⟨1, 0x53342fef⟩], 16498⟩]

private theorem payload4_pass : checkPacked original 18939 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18939 18955 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x53f430c9⟩], 16500⟩,
  ⟨[⟨1, 0x53f430cb⟩], 16500⟩,
  ⟨[⟨1, 0x53f430c5⟩], 16500⟩,
  ⟨[⟨1, 0x53f430c4⟩], 16500⟩,
  ⟨[⟨1, 0x53f430c6⟩], 16500⟩,
  ⟨[⟨1, 0x53f430c7⟩], 16500⟩,
  ⟨[⟨1, 0x53f430c8⟩], 16500⟩,
  ⟨[⟨1, 0x53f430ca⟩], 16500⟩,
  ⟨[⟨1, 0x53fc30cc⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30cd⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30ce⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30cf⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30d0⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30d1⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30d2⟩], 16501⟩,
  ⟨[⟨1, 0x53fc30d3⟩], 16501⟩]

private theorem payload5_pass : checkPacked original 18955 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18955 18971 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x540430d9⟩], 16502⟩,
  ⟨[⟨1, 0x540430db⟩], 16502⟩,
  ⟨[⟨1, 0x540430d5⟩], 16502⟩,
  ⟨[⟨1, 0x540430d4⟩], 16502⟩,
  ⟨[⟨1, 0x540430d6⟩], 16502⟩,
  ⟨[⟨1, 0x540430d7⟩], 16502⟩,
  ⟨[⟨1, 0x540430d8⟩], 16502⟩,
  ⟨[⟨1, 0x540430da⟩], 16502⟩,
  ⟨[⟨1, 0x540c30e1⟩], 16503⟩,
  ⟨[⟨1, 0x540c30e3⟩], 16503⟩,
  ⟨[⟨1, 0x540c30dd⟩], 16503⟩,
  ⟨[⟨1, 0x540c30df⟩], 16503⟩,
  ⟨[⟨1, 0x540c30dc⟩], 16503⟩,
  ⟨[⟨1, 0x540c30de⟩], 16503⟩,
  ⟨[⟨1, 0x540c30e0⟩], 16503⟩,
  ⟨[⟨1, 0x540c30e2⟩], 16503⟩]

private theorem payload6_pass : checkPacked original 18971 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18971 18987 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x541430eb⟩], 16504⟩,
  ⟨[⟨1, 0x541430e9⟩], 16504⟩,
  ⟨[⟨1, 0x541430e5⟩], 16504⟩,
  ⟨[⟨1, 0x541430e7⟩], 16504⟩,
  ⟨[⟨1, 0x541430e4⟩], 16504⟩,
  ⟨[⟨1, 0x541430e6⟩], 16504⟩,
  ⟨[⟨1, 0x541430e8⟩], 16504⟩,
  ⟨[⟨1, 0x541430ea⟩], 16504⟩,
  ⟨[⟨1, 0x54d431c5⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c1⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c0⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c2⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c3⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c4⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c6⟩], 16506⟩,
  ⟨[⟨1, 0x54d431c7⟩], 16506⟩]

private theorem payload7_pass : checkPacked original 18987 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18987 19003 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18875 19003 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part007
