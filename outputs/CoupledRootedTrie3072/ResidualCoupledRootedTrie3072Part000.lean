import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part000

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x5b8436dc⟩], 14053⟩,
  ⟨[⟨1, 0x5bcc3704⟩], 14108⟩,
  ⟨[⟨1, 0x5bcc3707⟩], 14108⟩,
  ⟨[⟨1, 0x5bcc3705⟩], 14108⟩,
  ⟨[⟨1, 0x5bcc3706⟩], 14108⟩,
  ⟨[⟨1, 0x5bd4370a⟩], 14109⟩,
  ⟨[⟨1, 0x5bd4370b⟩], 14109⟩,
  ⟨[⟨1, 0x5bd43708⟩], 14109⟩,
  ⟨[⟨1, 0x5bd43709⟩], 14109⟩,
  ⟨[⟨1, 0x5bdc370e⟩], 14110⟩,
  ⟨[⟨1, 0x5bdc370f⟩], 14110⟩,
  ⟨[⟨1, 0x5bdc370c⟩], 14110⟩,
  ⟨[⟨1, 0x5bdc370d⟩], 14110⟩,
  ⟨[⟨1, 0x5be43712⟩], 14111⟩,
  ⟨[⟨1, 0x5be43713⟩], 14111⟩,
  ⟨[⟨1, 0x5be43710⟩], 14111⟩]

private theorem payload0_pass : checkPacked original 17979 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 17979 17995 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x5be43711⟩], 14111⟩,
  ⟨[⟨1, 0x5bec3716⟩], 14112⟩,
  ⟨[⟨1, 0x5bec3717⟩], 14112⟩,
  ⟨[⟨1, 0x5bec3714⟩], 14112⟩,
  ⟨[⟨1, 0x5bec3715⟩], 14112⟩,
  ⟨[⟨1, 0x5bf4371b⟩], 14113⟩,
  ⟨[⟨1, 0x5bf4371a⟩], 14113⟩,
  ⟨[⟨1, 0x5bf43718⟩], 14113⟩,
  ⟨[⟨1, 0x5bf43719⟩], 14113⟩,
  ⟨[⟨1, 0x5c043722⟩], 14138⟩,
  ⟨[⟨1, 0x5c043725⟩], 14138⟩,
  ⟨[⟨1, 0x5c043724⟩], 14138⟩,
  ⟨[⟨1, 0x5c043723⟩], 14138⟩,
  ⟨[⟨1, 0x5c0c3727⟩], 14139⟩,
  ⟨[⟨1, 0x5c0c3728⟩], 14139⟩,
  ⟨[⟨1, 0x5c0c3726⟩], 14139⟩]

private theorem payload1_pass : checkPacked original 17995 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 17995 18011 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x5c0c3729⟩], 14139⟩,
  ⟨[⟨1, 0x5c14372b⟩], 14140⟩,
  ⟨[⟨1, 0x5c14372a⟩], 14140⟩,
  ⟨[⟨1, 0x5c14372c⟩], 14140⟩,
  ⟨[⟨1, 0x5c14372d⟩], 14140⟩,
  ⟨[⟨1, 0x5c1c372f⟩], 14141⟩,
  ⟨[⟨1, 0x5c1c3730⟩], 14141⟩,
  ⟨[⟨1, 0x5c1c372e⟩], 14141⟩,
  ⟨[⟨1, 0x5c1c3731⟩], 14141⟩,
  ⟨[⟨1, 0x5c243735⟩], 14142⟩,
  ⟨[⟨1, 0x5c243734⟩], 14142⟩,
  ⟨[⟨1, 0x5c243733⟩], 14142⟩,
  ⟨[⟨1, 0x5c243732⟩], 14142⟩,
  ⟨[⟨1, 0x5c2c3739⟩], 14143⟩,
  ⟨[⟨1, 0x5c2c3738⟩], 14143⟩,
  ⟨[⟨1, 0x5c2c3737⟩], 14143⟩]

private theorem payload2_pass : checkPacked original 18011 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18011 18027 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x5c2c3736⟩], 14143⟩,
  ⟨[⟨1, 0x5c3c3743⟩], 14168⟩,
  ⟨[⟨1, 0x5c3c3742⟩], 14168⟩,
  ⟨[⟨1, 0x5c3c3741⟩], 14168⟩,
  ⟨[⟨1, 0x5c3c3740⟩], 14168⟩,
  ⟨[⟨1, 0x5c443745⟩], 14169⟩,
  ⟨[⟨1, 0x5c443746⟩], 14169⟩,
  ⟨[⟨1, 0x5c443747⟩], 14169⟩,
  ⟨[⟨1, 0x5c443744⟩], 14169⟩,
  ⟨[⟨1, 0x5c4c3748⟩], 14170⟩,
  ⟨[⟨1, 0x5c4c3749⟩], 14170⟩,
  ⟨[⟨1, 0x5c4c374a⟩], 14170⟩,
  ⟨[⟨1, 0x5c4c374b⟩], 14170⟩,
  ⟨[⟨1, 0x5c54374d⟩], 14171⟩,
  ⟨[⟨1, 0x5c54374e⟩], 14171⟩,
  ⟨[⟨1, 0x5c54374f⟩], 14171⟩]

private theorem payload3_pass : checkPacked original 18027 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18027 18043 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x5c54374c⟩], 14171⟩,
  ⟨[⟨1, 0x5c5c3750⟩], 14172⟩,
  ⟨[⟨1, 0x5c5c3751⟩], 14172⟩,
  ⟨[⟨1, 0x5c5c3752⟩], 14172⟩,
  ⟨[⟨1, 0x5c5c3753⟩], 14172⟩,
  ⟨[⟨1, 0x5c643755⟩], 14173⟩,
  ⟨[⟨1, 0x5c643757⟩], 14173⟩,
  ⟨[⟨1, 0x5c643756⟩], 14173⟩,
  ⟨[⟨1, 0x5c643754⟩], 14173⟩,
  ⟨[⟨1, 0x5c743761⟩], 14198⟩,
  ⟨[⟨1, 0x5c743760⟩], 14198⟩,
  ⟨[⟨1, 0x5c74375f⟩], 14198⟩,
  ⟨[⟨1, 0x5c74375e⟩], 14198⟩,
  ⟨[⟨1, 0x5c7c3763⟩], 14199⟩,
  ⟨[⟨1, 0x5c7c3765⟩], 14199⟩,
  ⟨[⟨1, 0x5c7c3764⟩], 14199⟩]

private theorem payload4_pass : checkPacked original 18043 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18043 18059 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x5c7c3762⟩], 14199⟩,
  ⟨[⟨1, 0x5c843769⟩], 14200⟩,
  ⟨[⟨1, 0x5c843767⟩], 14200⟩,
  ⟨[⟨1, 0x5c843768⟩], 14200⟩,
  ⟨[⟨1, 0x5c843766⟩], 14200⟩,
  ⟨[⟨1, 0x5c8c376c⟩], 14201⟩,
  ⟨[⟨1, 0x5c8c376d⟩], 14201⟩,
  ⟨[⟨1, 0x5c8c376b⟩], 14201⟩,
  ⟨[⟨1, 0x5c8c376a⟩], 14201⟩,
  ⟨[⟨1, 0x5c94376f⟩], 14202⟩,
  ⟨[⟨1, 0x5c943771⟩], 14202⟩,
  ⟨[⟨1, 0x5c943770⟩], 14202⟩,
  ⟨[⟨1, 0x5c94376e⟩], 14202⟩,
  ⟨[⟨1, 0x5c9c3774⟩], 14203⟩,
  ⟨[⟨1, 0x5c9c3775⟩], 14203⟩,
  ⟨[⟨1, 0x5c9c3773⟩], 14203⟩]

private theorem payload5_pass : checkPacked original 18059 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18059 18075 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x5c9c3772⟩], 14203⟩,
  ⟨[⟨1, 0x5cf437a2⟩], 14260⟩,
  ⟨[⟨1, 0x5cfc37a7⟩], 14261⟩,
  ⟨[⟨1, 0x5cfc37a6⟩], 14261⟩,
  ⟨[⟨1, 0x5d2437bd⟩], 14289⟩,
  ⟨[⟨1, 0x5d2437bc⟩], 14289⟩,
  ⟨[⟨1, 0x5d3437c4⟩], 14291⟩,
  ⟨[⟨1, 0x5d3437c5⟩], 14291⟩,
  ⟨[⟨1, 0x5d8c37f4⟩], 14348⟩,
  ⟨[⟨1, 0x5d8c37f6⟩], 14348⟩,
  ⟨[⟨1, 0x5d8c37f5⟩], 14348⟩,
  ⟨[⟨1, 0x5d8c37f7⟩], 14348⟩,
  ⟨[⟨1, 0x5d9437fa⟩], 14349⟩,
  ⟨[⟨1, 0x5d9437f8⟩], 14349⟩,
  ⟨[⟨1, 0x5d9437f9⟩], 14349⟩,
  ⟨[⟨1, 0x5d9437fb⟩], 14349⟩]

private theorem payload6_pass : checkPacked original 18075 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18075 18091 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x5d9c37fc⟩], 14350⟩,
  ⟨[⟨1, 0x5d9c37fd⟩], 14350⟩,
  ⟨[⟨1, 0x5d9c37fe⟩], 14350⟩,
  ⟨[⟨1, 0x5d9c37ff⟩], 14350⟩,
  ⟨[⟨1, 0x5da43802⟩], 14351⟩,
  ⟨[⟨1, 0x5da43800⟩], 14351⟩,
  ⟨[⟨1, 0x5da43801⟩], 14351⟩,
  ⟨[⟨1, 0x5da43803⟩], 14351⟩,
  ⟨[⟨1, 0x5dac3804⟩], 14352⟩,
  ⟨[⟨1, 0x5dac3805⟩], 14352⟩,
  ⟨[⟨1, 0x5dac3806⟩], 14352⟩,
  ⟨[⟨1, 0x5dac3807⟩], 14352⟩,
  ⟨[⟨1, 0x5db43808⟩], 14353⟩,
  ⟨[⟨1, 0x5db43809⟩], 14353⟩,
  ⟨[⟨1, 0x5db4380a⟩], 14353⟩,
  ⟨[⟨1, 0x5db4380b⟩], 14353⟩]

private theorem payload7_pass : checkPacked original 18091 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18091 18107 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 17979 18107 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part000
