import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part001

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x350093c⟩], 1320⟩,
  ⟨[⟨1, 0x350093c⟩], 1385⟩,
  ⟨[⟨1, 0x350093c⟩], 1450⟩,
  ⟨[⟨1, 0x350093c⟩], 1515⟩,
  ⟨[⟨1, 0x360093d⟩], 1194⟩,
  ⟨[⟨1, 0x360093d⟩], 1259⟩,
  ⟨[⟨1, 0x360093d⟩], 1324⟩,
  ⟨[⟨1, 0x360093d⟩], 1389⟩,
  ⟨[⟨1, 0x360093d⟩], 1454⟩,
  ⟨[⟨1, 0x360093d⟩], 1519⟩,
  ⟨[⟨1, 0x370093e⟩], 1198⟩,
  ⟨[⟨1, 0x370093e⟩], 1263⟩,
  ⟨[⟨1, 0x370093e⟩], 1328⟩,
  ⟨[⟨1, 0x370093e⟩], 1393⟩,
  ⟨[⟨1, 0x370093e⟩], 1458⟩,
  ⟨[⟨1, 0x370093e⟩], 1523⟩]

private theorem payload0_pass : checkPacked original 16059 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 16059 16075 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x380093f⟩], 1202⟩,
  ⟨[⟨1, 0x380093f⟩], 1267⟩,
  ⟨[⟨1, 0x380093f⟩], 1332⟩,
  ⟨[⟨1, 0x380093f⟩], 1397⟩,
  ⟨[⟨1, 0x380093f⟩], 1462⟩,
  ⟨[⟨1, 0x380093f⟩], 1527⟩,
  ⟨[⟨1, 0x3900940⟩], 1206⟩,
  ⟨[⟨1, 0x3900940⟩], 1271⟩,
  ⟨[⟨1, 0x3900940⟩], 1336⟩,
  ⟨[⟨1, 0x3900940⟩], 1401⟩,
  ⟨[⟨1, 0x3900940⟩], 1466⟩,
  ⟨[⟨1, 0x3900940⟩], 1531⟩,
  ⟨[⟨1, 0x3a00941⟩], 1210⟩,
  ⟨[⟨1, 0x3a00941⟩], 1275⟩,
  ⟨[⟨1, 0x3a00941⟩], 1340⟩,
  ⟨[⟨1, 0x3a00941⟩], 1405⟩]

private theorem payload1_pass : checkPacked original 16075 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 16075 16091 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x3a00941⟩], 1470⟩,
  ⟨[⟨1, 0x3a00941⟩], 1535⟩,
  ⟨[⟨1, 0x3b00942⟩], 1214⟩,
  ⟨[⟨1, 0x3b00942⟩], 1279⟩,
  ⟨[⟨1, 0x3b00942⟩], 1344⟩,
  ⟨[⟨1, 0x3b00942⟩], 1409⟩,
  ⟨[⟨1, 0x3b00942⟩], 1474⟩,
  ⟨[⟨1, 0x3b00942⟩], 1539⟩,
  ⟨[⟨1, 0x3c00943⟩], 1218⟩,
  ⟨[⟨1, 0x3c00943⟩], 1283⟩,
  ⟨[⟨1, 0x3c00943⟩], 1348⟩,
  ⟨[⟨1, 0x3c00943⟩], 1413⟩,
  ⟨[⟨1, 0x3c00943⟩], 1478⟩,
  ⟨[⟨1, 0x3c00943⟩], 1543⟩,
  ⟨[⟨1, 0x3d00944⟩], 1222⟩,
  ⟨[⟨1, 0x3d00944⟩], 1287⟩]

private theorem payload2_pass : checkPacked original 16091 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 16091 16107 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x3d00944⟩], 1352⟩,
  ⟨[⟨1, 0x3d00944⟩], 1417⟩,
  ⟨[⟨1, 0x3d00944⟩], 1482⟩,
  ⟨[⟨1, 0x3d00944⟩], 1547⟩,
  ⟨[⟨1, 0x3e00945⟩], 1226⟩,
  ⟨[⟨1, 0x3e00945⟩], 1291⟩,
  ⟨[⟨1, 0x3e00945⟩], 1356⟩,
  ⟨[⟨1, 0x3e00945⟩], 1421⟩,
  ⟨[⟨1, 0x3e00945⟩], 1486⟩,
  ⟨[⟨1, 0x3e00945⟩], 1551⟩,
  ⟨[⟨1, 0x3f00946⟩], 1230⟩,
  ⟨[⟨1, 0x3f00946⟩], 1295⟩,
  ⟨[⟨1, 0x3f00946⟩], 1360⟩,
  ⟨[⟨1, 0x3f00946⟩], 1425⟩,
  ⟨[⟨1, 0x3f00946⟩], 1490⟩,
  ⟨[⟨1, 0x3f00946⟩], 1555⟩]

private theorem payload3_pass : checkPacked original 16107 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 16107 16123 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x4000947⟩], 1560⟩,
  ⟨[⟨1, 0x4000947⟩], 1625⟩,
  ⟨[⟨1, 0x4000947⟩], 1690⟩,
  ⟨[⟨1, 0x4000947⟩], 1755⟩,
  ⟨[⟨1, 0x4000947⟩], 1820⟩,
  ⟨[⟨1, 0x4000947⟩], 1885⟩,
  ⟨[⟨1, 0x4100948⟩], 1564⟩,
  ⟨[⟨1, 0x4100948⟩], 1629⟩,
  ⟨[⟨1, 0x4100948⟩], 1694⟩,
  ⟨[⟨1, 0x4100948⟩], 1759⟩,
  ⟨[⟨1, 0x4100948⟩], 1824⟩,
  ⟨[⟨1, 0x4100948⟩], 1889⟩,
  ⟨[⟨1, 0x4200949⟩], 1568⟩,
  ⟨[⟨1, 0x4200949⟩], 1633⟩,
  ⟨[⟨1, 0x4200949⟩], 1698⟩,
  ⟨[⟨1, 0x4200949⟩], 1763⟩]

private theorem payload4_pass : checkPacked original 16123 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 16123 16139 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x4200949⟩], 1828⟩,
  ⟨[⟨1, 0x4200949⟩], 1893⟩,
  ⟨[⟨1, 0x430094a⟩], 1572⟩,
  ⟨[⟨1, 0x430094a⟩], 1637⟩,
  ⟨[⟨1, 0x430094a⟩], 1702⟩,
  ⟨[⟨1, 0x430094a⟩], 1767⟩,
  ⟨[⟨1, 0x430094a⟩], 1832⟩,
  ⟨[⟨1, 0x430094a⟩], 1897⟩,
  ⟨[⟨1, 0x440094b⟩], 1576⟩,
  ⟨[⟨1, 0x440094b⟩], 1641⟩,
  ⟨[⟨1, 0x440094b⟩], 1706⟩,
  ⟨[⟨1, 0x440094b⟩], 1771⟩,
  ⟨[⟨1, 0x440094b⟩], 1836⟩,
  ⟨[⟨1, 0x440094b⟩], 1901⟩,
  ⟨[⟨1, 0x450094c⟩], 1580⟩,
  ⟨[⟨1, 0x450094c⟩], 1645⟩]

private theorem payload5_pass : checkPacked original 16139 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 16139 16155 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x450094c⟩], 1710⟩,
  ⟨[⟨1, 0x450094c⟩], 1775⟩,
  ⟨[⟨1, 0x450094c⟩], 1840⟩,
  ⟨[⟨1, 0x450094c⟩], 1905⟩,
  ⟨[⟨1, 0x460094d⟩], 1584⟩,
  ⟨[⟨1, 0x460094d⟩], 1649⟩,
  ⟨[⟨1, 0x460094d⟩], 1714⟩,
  ⟨[⟨1, 0x460094d⟩], 1779⟩,
  ⟨[⟨1, 0x460094d⟩], 1844⟩,
  ⟨[⟨1, 0x460094d⟩], 1909⟩,
  ⟨[⟨1, 0x470094e⟩], 1588⟩,
  ⟨[⟨1, 0x470094e⟩], 1653⟩,
  ⟨[⟨1, 0x470094e⟩], 1718⟩,
  ⟨[⟨1, 0x470094e⟩], 1783⟩,
  ⟨[⟨1, 0x470094e⟩], 1848⟩,
  ⟨[⟨1, 0x470094e⟩], 1913⟩]

private theorem payload6_pass : checkPacked original 16155 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 16155 16171 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x480094f⟩], 1592⟩,
  ⟨[⟨1, 0x480094f⟩], 1657⟩,
  ⟨[⟨1, 0x480094f⟩], 1722⟩,
  ⟨[⟨1, 0x480094f⟩], 1787⟩,
  ⟨[⟨1, 0x480094f⟩], 1852⟩,
  ⟨[⟨1, 0x480094f⟩], 1917⟩,
  ⟨[⟨1, 0x4900950⟩], 1596⟩,
  ⟨[⟨1, 0x4900950⟩], 1661⟩,
  ⟨[⟨1, 0x4900950⟩], 1726⟩,
  ⟨[⟨1, 0x4900950⟩], 1791⟩,
  ⟨[⟨1, 0x4900950⟩], 1856⟩,
  ⟨[⟨1, 0x4900950⟩], 1921⟩,
  ⟨[⟨1, 0x4a00951⟩], 1600⟩,
  ⟨[⟨1, 0x4a00951⟩], 1665⟩,
  ⟨[⟨1, 0x4a00951⟩], 1730⟩,
  ⟨[⟨1, 0x4a00951⟩], 1795⟩]

private theorem payload7_pass : checkPacked original 16171 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 16171 16187 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 16059 16187 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part001
