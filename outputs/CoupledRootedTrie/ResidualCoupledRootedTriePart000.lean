import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part000

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x2000927⟩], 780⟩,
  ⟨[⟨1, 0x2000927⟩], 845⟩,
  ⟨[⟨1, 0x2000927⟩], 910⟩,
  ⟨[⟨1, 0x2000927⟩], 975⟩,
  ⟨[⟨1, 0x2000927⟩], 1040⟩,
  ⟨[⟨1, 0x2000927⟩], 1105⟩,
  ⟨[⟨1, 0x2100928⟩], 784⟩,
  ⟨[⟨1, 0x2100928⟩], 849⟩,
  ⟨[⟨1, 0x2100928⟩], 914⟩,
  ⟨[⟨1, 0x2100928⟩], 979⟩,
  ⟨[⟨1, 0x2100928⟩], 1044⟩,
  ⟨[⟨1, 0x2100928⟩], 1109⟩,
  ⟨[⟨1, 0x2200929⟩], 788⟩,
  ⟨[⟨1, 0x2200929⟩], 853⟩,
  ⟨[⟨1, 0x2200929⟩], 918⟩,
  ⟨[⟨1, 0x2200929⟩], 983⟩]

private theorem payload0_pass : checkPacked original 15931 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 15931 15947 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x2200929⟩], 1048⟩,
  ⟨[⟨1, 0x2200929⟩], 1113⟩,
  ⟨[⟨1, 0x230092a⟩], 792⟩,
  ⟨[⟨1, 0x230092a⟩], 857⟩,
  ⟨[⟨1, 0x230092a⟩], 922⟩,
  ⟨[⟨1, 0x230092a⟩], 987⟩,
  ⟨[⟨1, 0x230092a⟩], 1052⟩,
  ⟨[⟨1, 0x230092a⟩], 1117⟩,
  ⟨[⟨1, 0x240092b⟩], 796⟩,
  ⟨[⟨1, 0x240092b⟩], 861⟩,
  ⟨[⟨1, 0x240092b⟩], 926⟩,
  ⟨[⟨1, 0x240092b⟩], 991⟩,
  ⟨[⟨1, 0x240092b⟩], 1056⟩,
  ⟨[⟨1, 0x240092b⟩], 1121⟩,
  ⟨[⟨1, 0x250092c⟩], 800⟩,
  ⟨[⟨1, 0x250092c⟩], 865⟩]

private theorem payload1_pass : checkPacked original 15947 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 15947 15963 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x250092c⟩], 930⟩,
  ⟨[⟨1, 0x250092c⟩], 995⟩,
  ⟨[⟨1, 0x250092c⟩], 1060⟩,
  ⟨[⟨1, 0x250092c⟩], 1125⟩,
  ⟨[⟨1, 0x260092d⟩], 804⟩,
  ⟨[⟨1, 0x260092d⟩], 869⟩,
  ⟨[⟨1, 0x260092d⟩], 934⟩,
  ⟨[⟨1, 0x260092d⟩], 999⟩,
  ⟨[⟨1, 0x260092d⟩], 1064⟩,
  ⟨[⟨1, 0x260092d⟩], 1129⟩,
  ⟨[⟨1, 0x270092e⟩], 808⟩,
  ⟨[⟨1, 0x270092e⟩], 873⟩,
  ⟨[⟨1, 0x270092e⟩], 938⟩,
  ⟨[⟨1, 0x270092e⟩], 1003⟩,
  ⟨[⟨1, 0x270092e⟩], 1068⟩,
  ⟨[⟨1, 0x270092e⟩], 1133⟩]

private theorem payload2_pass : checkPacked original 15963 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 15963 15979 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x280092f⟩], 812⟩,
  ⟨[⟨1, 0x280092f⟩], 877⟩,
  ⟨[⟨1, 0x280092f⟩], 942⟩,
  ⟨[⟨1, 0x280092f⟩], 1007⟩,
  ⟨[⟨1, 0x280092f⟩], 1072⟩,
  ⟨[⟨1, 0x280092f⟩], 1137⟩,
  ⟨[⟨1, 0x2900930⟩], 816⟩,
  ⟨[⟨1, 0x2900930⟩], 881⟩,
  ⟨[⟨1, 0x2900930⟩], 946⟩,
  ⟨[⟨1, 0x2900930⟩], 1011⟩,
  ⟨[⟨1, 0x2900930⟩], 1076⟩,
  ⟨[⟨1, 0x2900930⟩], 1141⟩,
  ⟨[⟨1, 0x2a00931⟩], 820⟩,
  ⟨[⟨1, 0x2a00931⟩], 885⟩,
  ⟨[⟨1, 0x2a00931⟩], 950⟩,
  ⟨[⟨1, 0x2a00931⟩], 1015⟩]

private theorem payload3_pass : checkPacked original 15979 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 15979 15995 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x2a00931⟩], 1080⟩,
  ⟨[⟨1, 0x2a00931⟩], 1145⟩,
  ⟨[⟨1, 0x2b00932⟩], 824⟩,
  ⟨[⟨1, 0x2b00932⟩], 889⟩,
  ⟨[⟨1, 0x2b00932⟩], 954⟩,
  ⟨[⟨1, 0x2b00932⟩], 1019⟩,
  ⟨[⟨1, 0x2b00932⟩], 1084⟩,
  ⟨[⟨1, 0x2b00932⟩], 1149⟩,
  ⟨[⟨1, 0x2c00933⟩], 828⟩,
  ⟨[⟨1, 0x2c00933⟩], 893⟩,
  ⟨[⟨1, 0x2c00933⟩], 958⟩,
  ⟨[⟨1, 0x2c00933⟩], 1023⟩,
  ⟨[⟨1, 0x2c00933⟩], 1088⟩,
  ⟨[⟨1, 0x2c00933⟩], 1153⟩,
  ⟨[⟨1, 0x2d00934⟩], 832⟩,
  ⟨[⟨1, 0x2d00934⟩], 897⟩]

private theorem payload4_pass : checkPacked original 15995 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 15995 16011 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x2d00934⟩], 962⟩,
  ⟨[⟨1, 0x2d00934⟩], 1027⟩,
  ⟨[⟨1, 0x2d00934⟩], 1092⟩,
  ⟨[⟨1, 0x2d00934⟩], 1157⟩,
  ⟨[⟨1, 0x2e00935⟩], 836⟩,
  ⟨[⟨1, 0x2e00935⟩], 901⟩,
  ⟨[⟨1, 0x2e00935⟩], 966⟩,
  ⟨[⟨1, 0x2e00935⟩], 1031⟩,
  ⟨[⟨1, 0x2e00935⟩], 1096⟩,
  ⟨[⟨1, 0x2e00935⟩], 1161⟩,
  ⟨[⟨1, 0x2f00936⟩], 840⟩,
  ⟨[⟨1, 0x2f00936⟩], 905⟩,
  ⟨[⟨1, 0x2f00936⟩], 970⟩,
  ⟨[⟨1, 0x2f00936⟩], 1035⟩,
  ⟨[⟨1, 0x2f00936⟩], 1100⟩,
  ⟨[⟨1, 0x2f00936⟩], 1165⟩]

private theorem payload5_pass : checkPacked original 16011 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 16011 16027 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x3000937⟩], 1170⟩,
  ⟨[⟨1, 0x3000937⟩], 1235⟩,
  ⟨[⟨1, 0x3000937⟩], 1300⟩,
  ⟨[⟨1, 0x3000937⟩], 1365⟩,
  ⟨[⟨1, 0x3000937⟩], 1430⟩,
  ⟨[⟨1, 0x3000937⟩], 1495⟩,
  ⟨[⟨1, 0x3100938⟩], 1174⟩,
  ⟨[⟨1, 0x3100938⟩], 1239⟩,
  ⟨[⟨1, 0x3100938⟩], 1304⟩,
  ⟨[⟨1, 0x3100938⟩], 1369⟩,
  ⟨[⟨1, 0x3100938⟩], 1434⟩,
  ⟨[⟨1, 0x3100938⟩], 1499⟩,
  ⟨[⟨1, 0x3200939⟩], 1178⟩,
  ⟨[⟨1, 0x3200939⟩], 1243⟩,
  ⟨[⟨1, 0x3200939⟩], 1308⟩,
  ⟨[⟨1, 0x3200939⟩], 1373⟩]

private theorem payload6_pass : checkPacked original 16027 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 16027 16043 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x3200939⟩], 1438⟩,
  ⟨[⟨1, 0x3200939⟩], 1503⟩,
  ⟨[⟨1, 0x330093a⟩], 1182⟩,
  ⟨[⟨1, 0x330093a⟩], 1247⟩,
  ⟨[⟨1, 0x330093a⟩], 1312⟩,
  ⟨[⟨1, 0x330093a⟩], 1377⟩,
  ⟨[⟨1, 0x330093a⟩], 1442⟩,
  ⟨[⟨1, 0x330093a⟩], 1507⟩,
  ⟨[⟨1, 0x340093b⟩], 1186⟩,
  ⟨[⟨1, 0x340093b⟩], 1251⟩,
  ⟨[⟨1, 0x340093b⟩], 1316⟩,
  ⟨[⟨1, 0x340093b⟩], 1381⟩,
  ⟨[⟨1, 0x340093b⟩], 1446⟩,
  ⟨[⟨1, 0x340093b⟩], 1511⟩,
  ⟨[⟨1, 0x350093c⟩], 1190⟩,
  ⟨[⟨1, 0x350093c⟩], 1255⟩]

private theorem payload7_pass : checkPacked original 16043 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 16043 16059 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 15931 16059 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part000
