import ResidualCoupledRootedTrie3072Data

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part006

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x30fc105c⟩], 16331⟩,
  ⟨[⟨1, 0x30fc105e⟩], 16331⟩,
  ⟨[⟨1, 0x30fc1060⟩], 16331⟩,
  ⟨[⟨1, 0x30fc1064⟩], 16331⟩,
  ⟨[⟨1, 0x30fc1058⟩], 16331⟩,
  ⟨[⟨1, 0x30fc1066⟩], 16331⟩,
  ⟨[⟨1, 0x30fc1062⟩], 16331⟩,
  ⟨[⟨1, 0x30fc105a⟩], 16331⟩,
  ⟨[⟨1, 0x31041076⟩], 16332⟩,
  ⟨[⟨1, 0x31041068⟩], 16332⟩,
  ⟨[⟨1, 0x3104106a⟩], 16332⟩,
  ⟨[⟨1, 0x3104106c⟩], 16332⟩,
  ⟨[⟨1, 0x3104106e⟩], 16332⟩,
  ⟨[⟨1, 0x31041070⟩], 16332⟩,
  ⟨[⟨1, 0x31041072⟩], 16332⟩,
  ⟨[⟨1, 0x31041074⟩], 16332⟩]

private theorem payload0_pass : checkPacked original 18747 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 18747 18763 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x310c1078⟩], 16333⟩,
  ⟨[⟨1, 0x310c1080⟩], 16333⟩,
  ⟨[⟨1, 0x310c1084⟩], 16333⟩,
  ⟨[⟨1, 0x310c107e⟩], 16333⟩,
  ⟨[⟨1, 0x310c107c⟩], 16333⟩,
  ⟨[⟨1, 0x310c1086⟩], 16333⟩,
  ⟨[⟨1, 0x310c107a⟩], 16333⟩,
  ⟨[⟨1, 0x310c1082⟩], 16333⟩,
  ⟨[⟨1, 0x31141090⟩], 16334⟩,
  ⟨[⟨1, 0x31141094⟩], 16334⟩,
  ⟨[⟨1, 0x31141088⟩], 16334⟩,
  ⟨[⟨1, 0x3114108c⟩], 16334⟩,
  ⟨[⟨1, 0x3114108e⟩], 16334⟩,
  ⟨[⟨1, 0x31141096⟩], 16334⟩,
  ⟨[⟨1, 0x3114108a⟩], 16334⟩,
  ⟨[⟨1, 0x31141092⟩], 16334⟩]

private theorem payload1_pass : checkPacked original 18763 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 18763 18779 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x316c1146⟩], 16337⟩,
  ⟨[⟨1, 0x316c114e⟩], 16337⟩,
  ⟨[⟨1, 0x316c114c⟩], 16337⟩,
  ⟨[⟨1, 0x316c1148⟩], 16337⟩,
  ⟨[⟨1, 0x316c1144⟩], 16337⟩,
  ⟨[⟨1, 0x316c1140⟩], 16337⟩,
  ⟨[⟨1, 0x316c1142⟩], 16337⟩,
  ⟨[⟨1, 0x316c114a⟩], 16337⟩,
  ⟨[⟨1, 0x3174115c⟩], 16338⟩,
  ⟨[⟨1, 0x31741158⟩], 16338⟩,
  ⟨[⟨1, 0x3174115e⟩], 16338⟩,
  ⟨[⟨1, 0x31741156⟩], 16338⟩,
  ⟨[⟨1, 0x31741150⟩], 16338⟩,
  ⟨[⟨1, 0x31741154⟩], 16338⟩,
  ⟨[⟨1, 0x31741152⟩], 16338⟩,
  ⟨[⟨1, 0x3174115a⟩], 16338⟩]

private theorem payload2_pass : checkPacked original 18779 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 18779 18795 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x317c1160⟩], 16339⟩,
  ⟨[⟨1, 0x317c1168⟩], 16339⟩,
  ⟨[⟨1, 0x317c1162⟩], 16339⟩,
  ⟨[⟨1, 0x317c1164⟩], 16339⟩,
  ⟨[⟨1, 0x317c1166⟩], 16339⟩,
  ⟨[⟨1, 0x317c116a⟩], 16339⟩,
  ⟨[⟨1, 0x317c116c⟩], 16339⟩,
  ⟨[⟨1, 0x317c116e⟩], 16339⟩,
  ⟨[⟨1, 0x3184117c⟩], 16340⟩,
  ⟨[⟨1, 0x31841178⟩], 16340⟩,
  ⟨[⟨1, 0x3184117e⟩], 16340⟩,
  ⟨[⟨1, 0x31841174⟩], 16340⟩,
  ⟨[⟨1, 0x31841170⟩], 16340⟩,
  ⟨[⟨1, 0x31841176⟩], 16340⟩,
  ⟨[⟨1, 0x31841172⟩], 16340⟩,
  ⟨[⟨1, 0x3184117a⟩], 16340⟩]

private theorem payload3_pass : checkPacked original 18795 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 18795 18811 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x31dc122e⟩], 16343⟩,
  ⟨[⟨1, 0x31dc1230⟩], 16343⟩,
  ⟨[⟨1, 0x31dc1232⟩], 16343⟩,
  ⟨[⟨1, 0x31dc122c⟩], 16343⟩,
  ⟨[⟨1, 0x31dc1228⟩], 16343⟩,
  ⟨[⟨1, 0x31dc1236⟩], 16343⟩,
  ⟨[⟨1, 0x31dc1234⟩], 16343⟩,
  ⟨[⟨1, 0x31dc122a⟩], 16343⟩,
  ⟨[⟨1, 0x31e4123e⟩], 16344⟩,
  ⟨[⟨1, 0x31e41238⟩], 16344⟩,
  ⟨[⟨1, 0x31e4123c⟩], 16344⟩,
  ⟨[⟨1, 0x31e41240⟩], 16344⟩,
  ⟨[⟨1, 0x31e41242⟩], 16344⟩,
  ⟨[⟨1, 0x31e41246⟩], 16344⟩,
  ⟨[⟨1, 0x31e41244⟩], 16344⟩,
  ⟨[⟨1, 0x31e4123a⟩], 16344⟩]

private theorem payload4_pass : checkPacked original 18811 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 18811 18827 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x31ec1248⟩], 16345⟩,
  ⟨[⟨1, 0x31ec1252⟩], 16345⟩,
  ⟨[⟨1, 0x31ec1250⟩], 16345⟩,
  ⟨[⟨1, 0x31ec124e⟩], 16345⟩,
  ⟨[⟨1, 0x31ec124c⟩], 16345⟩,
  ⟨[⟨1, 0x31ec124a⟩], 16345⟩,
  ⟨[⟨1, 0x31ec1254⟩], 16345⟩,
  ⟨[⟨1, 0x31ec1256⟩], 16345⟩,
  ⟨[⟨1, 0x31f4125c⟩], 16346⟩,
  ⟨[⟨1, 0x31f41258⟩], 16346⟩,
  ⟨[⟨1, 0x31f4125e⟩], 16346⟩,
  ⟨[⟨1, 0x31f41260⟩], 16346⟩,
  ⟨[⟨1, 0x31f41262⟩], 16346⟩,
  ⟨[⟨1, 0x31f41266⟩], 16346⟩,
  ⟨[⟨1, 0x31f4125a⟩], 16346⟩,
  ⟨[⟨1, 0x31f41264⟩], 16346⟩]

private theorem payload5_pass : checkPacked original 18827 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 18827 18843 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x4eb42ae0⟩], 16464⟩,
  ⟨[⟨1, 0x4ebc2ae9⟩], 16465⟩,
  ⟨[⟨1, 0x4ebc2ae4⟩], 16465⟩,
  ⟨[⟨1, 0x4ebc2ae8⟩], 16465⟩,
  ⟨[⟨1, 0x4ec42aec⟩], 16466⟩,
  ⟨[⟨1, 0x4ec42aee⟩], 16466⟩,
  ⟨[⟨1, 0x4ec42af0⟩], 16466⟩,
  ⟨[⟨1, 0x4ecc2af4⟩], 16467⟩,
  ⟨[⟨1, 0x4ecc2af6⟩], 16467⟩,
  ⟨[⟨1, 0x4ed42afc⟩], 16468⟩,
  ⟨[⟨1, 0x4ed42b00⟩], 16468⟩,
  ⟨[⟨1, 0x4f942bdc⟩], 16470⟩,
  ⟨[⟨1, 0x4f9c2be0⟩], 16471⟩,
  ⟨[⟨1, 0x4fa42be8⟩], 16472⟩,
  ⟨[⟨1, 0x4fa42bec⟩], 16472⟩,
  ⟨[⟨1, 0x4fa42beb⟩], 16472⟩]

private theorem payload6_pass : checkPacked original 18843 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 18843 18859 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x4fa42bea⟩], 16472⟩,
  ⟨[⟨1, 0x4fac2bf0⟩], 16473⟩,
  ⟨[⟨1, 0x4fac2bf2⟩], 16473⟩,
  ⟨[⟨1, 0x4fb42bfc⟩], 16474⟩,
  ⟨[⟨1, 0x4fb42bf9⟩], 16474⟩,
  ⟨[⟨1, 0x4fb42bf8⟩], 16474⟩,
  ⟨[⟨1, 0x50742cd7⟩], 16476⟩,
  ⟨[⟨1, 0x50742cd8⟩], 16476⟩,
  ⟨[⟨1, 0x50742cd5⟩], 16476⟩,
  ⟨[⟨1, 0x507c2cdc⟩], 16477⟩,
  ⟨[⟨1, 0x50842ce4⟩], 16478⟩,
  ⟨[⟨1, 0x50842ce8⟩], 16478⟩,
  ⟨[⟨1, 0x508c2cec⟩], 16479⟩,
  ⟨[⟨1, 0x508c2ced⟩], 16479⟩,
  ⟨[⟨1, 0x50942cf8⟩], 16480⟩,
  ⟨[⟨1, 0x50942cf5⟩], 16480⟩]

private theorem payload7_pass : checkPacked original 18859 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 18859 18875 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 18747 18875 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.Part006
