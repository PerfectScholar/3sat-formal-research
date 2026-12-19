import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part015

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x58fc3585⟩], 13719⟩,
  ⟨[⟨1, 0x59043589⟩], 13720⟩,
  ⟨[⟨1, 0x59043587⟩], 13720⟩,
  ⟨[⟨1, 0x59043586⟩], 13720⟩,
  ⟨[⟨1, 0x59043588⟩], 13720⟩,
  ⟨[⟨1, 0x590c358a⟩], 13721⟩,
  ⟨[⟨1, 0x590c358b⟩], 13721⟩,
  ⟨[⟨1, 0x590c358d⟩], 13721⟩,
  ⟨[⟨1, 0x590c358c⟩], 13721⟩,
  ⟨[⟨1, 0x59143590⟩], 13722⟩,
  ⟨[⟨1, 0x59143591⟩], 13722⟩,
  ⟨[⟨1, 0x5914358e⟩], 13722⟩,
  ⟨[⟨1, 0x5914358f⟩], 13722⟩,
  ⟨[⟨1, 0x591c3592⟩], 13723⟩,
  ⟨[⟨1, 0x591c3593⟩], 13723⟩,
  ⟨[⟨1, 0x591c3595⟩], 13723⟩]

private theorem payload0_pass : checkPacked original 17851 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17851 17867 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x591c3594⟩], 13723⟩,
  ⟨[⟨1, 0x597435c2⟩], 13780⟩,
  ⟨[⟨1, 0x597c35c6⟩], 13781⟩,
  ⟨[⟨1, 0x598435ca⟩], 13782⟩,
  ⟨[⟨1, 0x59a435dd⟩], 13809⟩,
  ⟨[⟨1, 0x59a435dc⟩], 13809⟩,
  ⟨[⟨1, 0x59b435e5⟩], 13811⟩,
  ⟨[⟨1, 0x59bc35e8⟩], 13812⟩,
  ⟨[⟨1, 0x59c435ec⟩], 13813⟩,
  ⟨[⟨1, 0x59ec3602⟩], 13841⟩,
  ⟨[⟨1, 0x5a0c3614⟩], 13868⟩,
  ⟨[⟨1, 0x5a0c3616⟩], 13868⟩,
  ⟨[⟨1, 0x5a0c3615⟩], 13868⟩,
  ⟨[⟨1, 0x5a0c3617⟩], 13868⟩,
  ⟨[⟨1, 0x5a14361b⟩], 13869⟩,
  ⟨[⟨1, 0x5a14361a⟩], 13869⟩]

private theorem payload1_pass : checkPacked original 17867 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17867 17883 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x5a143618⟩], 13869⟩,
  ⟨[⟨1, 0x5a143619⟩], 13869⟩,
  ⟨[⟨1, 0x5a1c361c⟩], 13870⟩,
  ⟨[⟨1, 0x5a1c361d⟩], 13870⟩,
  ⟨[⟨1, 0x5a1c361e⟩], 13870⟩,
  ⟨[⟨1, 0x5a1c361f⟩], 13870⟩,
  ⟨[⟨1, 0x5a243623⟩], 13871⟩,
  ⟨[⟨1, 0x5a243622⟩], 13871⟩,
  ⟨[⟨1, 0x5a243620⟩], 13871⟩,
  ⟨[⟨1, 0x5a243621⟩], 13871⟩,
  ⟨[⟨1, 0x5a2c3624⟩], 13872⟩,
  ⟨[⟨1, 0x5a2c3627⟩], 13872⟩,
  ⟨[⟨1, 0x5a2c3625⟩], 13872⟩,
  ⟨[⟨1, 0x5a2c3626⟩], 13872⟩,
  ⟨[⟨1, 0x5a343628⟩], 13873⟩,
  ⟨[⟨1, 0x5a343629⟩], 13873⟩]

private theorem payload2_pass : checkPacked original 17883 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 17883 17899 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x5a34362a⟩], 13873⟩,
  ⟨[⟨1, 0x5a34362b⟩], 13873⟩,
  ⟨[⟨1, 0x5a443633⟩], 13898⟩,
  ⟨[⟨1, 0x5a443635⟩], 13898⟩,
  ⟨[⟨1, 0x5a443634⟩], 13898⟩,
  ⟨[⟨1, 0x5a443632⟩], 13898⟩,
  ⟨[⟨1, 0x5a4c3638⟩], 13899⟩,
  ⟨[⟨1, 0x5a4c3636⟩], 13899⟩,
  ⟨[⟨1, 0x5a4c3637⟩], 13899⟩,
  ⟨[⟨1, 0x5a4c3639⟩], 13899⟩,
  ⟨[⟨1, 0x5a54363a⟩], 13900⟩,
  ⟨[⟨1, 0x5a54363b⟩], 13900⟩,
  ⟨[⟨1, 0x5a54363c⟩], 13900⟩,
  ⟨[⟨1, 0x5a54363d⟩], 13900⟩,
  ⟨[⟨1, 0x5a5c3640⟩], 13901⟩,
  ⟨[⟨1, 0x5a5c363e⟩], 13901⟩]

private theorem payload3_pass : checkPacked original 17899 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 17899 17915 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x5a5c363f⟩], 13901⟩,
  ⟨[⟨1, 0x5a5c3641⟩], 13901⟩,
  ⟨[⟨1, 0x5a643645⟩], 13902⟩,
  ⟨[⟨1, 0x5a643642⟩], 13902⟩,
  ⟨[⟨1, 0x5a643643⟩], 13902⟩,
  ⟨[⟨1, 0x5a643644⟩], 13902⟩,
  ⟨[⟨1, 0x5a6c3647⟩], 13903⟩,
  ⟨[⟨1, 0x5a6c3649⟩], 13903⟩,
  ⟨[⟨1, 0x5a6c3646⟩], 13903⟩,
  ⟨[⟨1, 0x5a6c3648⟩], 13903⟩,
  ⟨[⟨1, 0x5a7c3653⟩], 13928⟩,
  ⟨[⟨1, 0x5a7c3651⟩], 13928⟩,
  ⟨[⟨1, 0x5a7c3652⟩], 13928⟩,
  ⟨[⟨1, 0x5a7c3650⟩], 13928⟩,
  ⟨[⟨1, 0x5a843655⟩], 13929⟩,
  ⟨[⟨1, 0x5a843657⟩], 13929⟩]

private theorem payload4_pass : checkPacked original 17915 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 17915 17931 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x5a843654⟩], 13929⟩,
  ⟨[⟨1, 0x5a843656⟩], 13929⟩,
  ⟨[⟨1, 0x5a8c3659⟩], 13930⟩,
  ⟨[⟨1, 0x5a8c365b⟩], 13930⟩,
  ⟨[⟨1, 0x5a8c3658⟩], 13930⟩,
  ⟨[⟨1, 0x5a8c365a⟩], 13930⟩,
  ⟨[⟨1, 0x5a94365d⟩], 13931⟩,
  ⟨[⟨1, 0x5a94365f⟩], 13931⟩,
  ⟨[⟨1, 0x5a94365c⟩], 13931⟩,
  ⟨[⟨1, 0x5a94365e⟩], 13931⟩,
  ⟨[⟨1, 0x5a9c3663⟩], 13932⟩,
  ⟨[⟨1, 0x5a9c3661⟩], 13932⟩,
  ⟨[⟨1, 0x5a9c3660⟩], 13932⟩,
  ⟨[⟨1, 0x5a9c3662⟩], 13932⟩,
  ⟨[⟨1, 0x5aa43665⟩], 13933⟩,
  ⟨[⟨1, 0x5aa43667⟩], 13933⟩]

private theorem payload5_pass : checkPacked original 17931 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 17931 17947 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x5aa43664⟩], 13933⟩,
  ⟨[⟨1, 0x5aa43666⟩], 13933⟩,
  ⟨[⟨1, 0x5ab4366f⟩], 13958⟩,
  ⟨[⟨1, 0x5ab43671⟩], 13958⟩,
  ⟨[⟨1, 0x5ab43670⟩], 13958⟩,
  ⟨[⟨1, 0x5ab4366e⟩], 13958⟩,
  ⟨[⟨1, 0x5abc3672⟩], 13959⟩,
  ⟨[⟨1, 0x5abc3673⟩], 13959⟩,
  ⟨[⟨1, 0x5abc3675⟩], 13959⟩,
  ⟨[⟨1, 0x5abc3674⟩], 13959⟩,
  ⟨[⟨1, 0x5ac43679⟩], 13960⟩,
  ⟨[⟨1, 0x5ac43676⟩], 13960⟩,
  ⟨[⟨1, 0x5ac43677⟩], 13960⟩,
  ⟨[⟨1, 0x5ac43678⟩], 13960⟩,
  ⟨[⟨1, 0x5acc367a⟩], 13961⟩,
  ⟨[⟨1, 0x5acc367b⟩], 13961⟩]

private theorem payload6_pass : checkPacked original 17947 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 17947 17963 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x5acc367c⟩], 13961⟩,
  ⟨[⟨1, 0x5acc367d⟩], 13961⟩,
  ⟨[⟨1, 0x5ad43681⟩], 13962⟩,
  ⟨[⟨1, 0x5ad4367e⟩], 13962⟩,
  ⟨[⟨1, 0x5ad4367f⟩], 13962⟩,
  ⟨[⟨1, 0x5ad43680⟩], 13962⟩,
  ⟨[⟨1, 0x5adc3684⟩], 13963⟩,
  ⟨[⟨1, 0x5adc3683⟩], 13963⟩,
  ⟨[⟨1, 0x5adc3682⟩], 13963⟩,
  ⟨[⟨1, 0x5adc3685⟩], 13963⟩,
  ⟨[⟨1, 0x5b2c36ae⟩], 14019⟩,
  ⟨[⟨1, 0x5b3c36b6⟩], 14021⟩,
  ⟨[⟨1, 0x5b4c36be⟩], 14023⟩,
  ⟨[⟨1, 0x5b6436cd⟩], 14049⟩,
  ⟨[⟨1, 0x5b7436d5⟩], 14051⟩,
  ⟨[⟨1, 0x5b7436d6⟩], 14051⟩]

private theorem payload7_pass : checkPacked original 17963 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 17963 17979 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17851 17979 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part015
