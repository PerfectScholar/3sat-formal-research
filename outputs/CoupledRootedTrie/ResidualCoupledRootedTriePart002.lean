import ResidualCoupledRootedTrieData

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part002

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List PackedStep := [
  ⟨[⟨1, 0x4a00951⟩], 1860⟩,
  ⟨[⟨1, 0x4a00951⟩], 1925⟩,
  ⟨[⟨1, 0x4b00952⟩], 1604⟩,
  ⟨[⟨1, 0x4b00952⟩], 1669⟩,
  ⟨[⟨1, 0x4b00952⟩], 1734⟩,
  ⟨[⟨1, 0x4b00952⟩], 1799⟩,
  ⟨[⟨1, 0x4b00952⟩], 1864⟩,
  ⟨[⟨1, 0x4b00952⟩], 1929⟩,
  ⟨[⟨1, 0x4c00953⟩], 1608⟩,
  ⟨[⟨1, 0x4c00953⟩], 1673⟩,
  ⟨[⟨1, 0x4c00953⟩], 1738⟩,
  ⟨[⟨1, 0x4c00953⟩], 1803⟩,
  ⟨[⟨1, 0x4c00953⟩], 1868⟩,
  ⟨[⟨1, 0x4c00953⟩], 1933⟩,
  ⟨[⟨1, 0x4d00954⟩], 1612⟩,
  ⟨[⟨1, 0x4d00954⟩], 1677⟩]

private theorem payload0_pass : checkPacked original 16187 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 16187 16203 :=
  checkPacked_advances payload0_pass

private def payload1 : List PackedStep := [
  ⟨[⟨1, 0x4d00954⟩], 1742⟩,
  ⟨[⟨1, 0x4d00954⟩], 1807⟩,
  ⟨[⟨1, 0x4d00954⟩], 1872⟩,
  ⟨[⟨1, 0x4d00954⟩], 1937⟩,
  ⟨[⟨1, 0x4e00955⟩], 1616⟩,
  ⟨[⟨1, 0x4e00955⟩], 1681⟩,
  ⟨[⟨1, 0x4e00955⟩], 1746⟩,
  ⟨[⟨1, 0x4e00955⟩], 1811⟩,
  ⟨[⟨1, 0x4e00955⟩], 1876⟩,
  ⟨[⟨1, 0x4e00955⟩], 1941⟩,
  ⟨[⟨1, 0x4f00956⟩], 1620⟩,
  ⟨[⟨1, 0x4f00956⟩], 1685⟩,
  ⟨[⟨1, 0x4f00956⟩], 1750⟩,
  ⟨[⟨1, 0x4f00956⟩], 1815⟩,
  ⟨[⟨1, 0x4f00956⟩], 1880⟩,
  ⟨[⟨1, 0x4f00956⟩], 1945⟩]

private theorem payload1_pass : checkPacked original 16203 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 16203 16219 :=
  checkPacked_advances payload1_pass

private def payload2 : List PackedStep := [
  ⟨[⟨1, 0x5000957⟩], 1950⟩,
  ⟨[⟨1, 0x5000957⟩], 2015⟩,
  ⟨[⟨1, 0x5000957⟩], 2080⟩,
  ⟨[⟨1, 0x5000957⟩], 2145⟩,
  ⟨[⟨1, 0x5000957⟩], 2210⟩,
  ⟨[⟨1, 0x5000957⟩], 2275⟩,
  ⟨[⟨1, 0x5100958⟩], 1954⟩,
  ⟨[⟨1, 0x5100958⟩], 2019⟩,
  ⟨[⟨1, 0x5100958⟩], 2084⟩,
  ⟨[⟨1, 0x5100958⟩], 2149⟩,
  ⟨[⟨1, 0x5100958⟩], 2214⟩,
  ⟨[⟨1, 0x5100958⟩], 2279⟩,
  ⟨[⟨1, 0x5200959⟩], 1958⟩,
  ⟨[⟨1, 0x5200959⟩], 2023⟩,
  ⟨[⟨1, 0x5200959⟩], 2088⟩,
  ⟨[⟨1, 0x5200959⟩], 2153⟩]

private theorem payload2_pass : checkPacked original 16219 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 16219 16235 :=
  checkPacked_advances payload2_pass

private def payload3 : List PackedStep := [
  ⟨[⟨1, 0x5200959⟩], 2218⟩,
  ⟨[⟨1, 0x5200959⟩], 2283⟩,
  ⟨[⟨1, 0x530095a⟩], 1962⟩,
  ⟨[⟨1, 0x530095a⟩], 2027⟩,
  ⟨[⟨1, 0x530095a⟩], 2092⟩,
  ⟨[⟨1, 0x530095a⟩], 2157⟩,
  ⟨[⟨1, 0x530095a⟩], 2222⟩,
  ⟨[⟨1, 0x530095a⟩], 2287⟩,
  ⟨[⟨1, 0x540095b⟩], 1966⟩,
  ⟨[⟨1, 0x540095b⟩], 2031⟩,
  ⟨[⟨1, 0x540095b⟩], 2096⟩,
  ⟨[⟨1, 0x540095b⟩], 2161⟩,
  ⟨[⟨1, 0x540095b⟩], 2226⟩,
  ⟨[⟨1, 0x540095b⟩], 2291⟩,
  ⟨[⟨1, 0x550095c⟩], 1970⟩,
  ⟨[⟨1, 0x550095c⟩], 2035⟩]

private theorem payload3_pass : checkPacked original 16235 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 16235 16251 :=
  checkPacked_advances payload3_pass

private def payload4 : List PackedStep := [
  ⟨[⟨1, 0x550095c⟩], 2100⟩,
  ⟨[⟨1, 0x550095c⟩], 2165⟩,
  ⟨[⟨1, 0x550095c⟩], 2230⟩,
  ⟨[⟨1, 0x550095c⟩], 2295⟩,
  ⟨[⟨1, 0x560095d⟩], 1974⟩,
  ⟨[⟨1, 0x560095d⟩], 2039⟩,
  ⟨[⟨1, 0x560095d⟩], 2104⟩,
  ⟨[⟨1, 0x560095d⟩], 2169⟩,
  ⟨[⟨1, 0x560095d⟩], 2234⟩,
  ⟨[⟨1, 0x560095d⟩], 2299⟩,
  ⟨[⟨1, 0x570095e⟩], 1978⟩,
  ⟨[⟨1, 0x570095e⟩], 2043⟩,
  ⟨[⟨1, 0x570095e⟩], 2108⟩,
  ⟨[⟨1, 0x570095e⟩], 2173⟩,
  ⟨[⟨1, 0x570095e⟩], 2238⟩,
  ⟨[⟨1, 0x570095e⟩], 2303⟩]

private theorem payload4_pass : checkPacked original 16251 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 16251 16267 :=
  checkPacked_advances payload4_pass

private def payload5 : List PackedStep := [
  ⟨[⟨1, 0x580095f⟩], 1982⟩,
  ⟨[⟨1, 0x580095f⟩], 2047⟩,
  ⟨[⟨1, 0x580095f⟩], 2112⟩,
  ⟨[⟨1, 0x580095f⟩], 2177⟩,
  ⟨[⟨1, 0x580095f⟩], 2242⟩,
  ⟨[⟨1, 0x580095f⟩], 2307⟩,
  ⟨[⟨1, 0x5900960⟩], 1986⟩,
  ⟨[⟨1, 0x5900960⟩], 2051⟩,
  ⟨[⟨1, 0x5900960⟩], 2116⟩,
  ⟨[⟨1, 0x5900960⟩], 2181⟩,
  ⟨[⟨1, 0x5900960⟩], 2246⟩,
  ⟨[⟨1, 0x5900960⟩], 2311⟩,
  ⟨[⟨1, 0x5a00961⟩], 1990⟩,
  ⟨[⟨1, 0x5a00961⟩], 2055⟩,
  ⟨[⟨1, 0x5a00961⟩], 2120⟩,
  ⟨[⟨1, 0x5a00961⟩], 2185⟩]

private theorem payload5_pass : checkPacked original 16267 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 16267 16283 :=
  checkPacked_advances payload5_pass

private def payload6 : List PackedStep := [
  ⟨[⟨1, 0x5a00961⟩], 2250⟩,
  ⟨[⟨1, 0x5a00961⟩], 2315⟩,
  ⟨[⟨1, 0x5b00962⟩], 1994⟩,
  ⟨[⟨1, 0x5b00962⟩], 2059⟩,
  ⟨[⟨1, 0x5b00962⟩], 2124⟩,
  ⟨[⟨1, 0x5b00962⟩], 2189⟩,
  ⟨[⟨1, 0x5b00962⟩], 2254⟩,
  ⟨[⟨1, 0x5b00962⟩], 2319⟩,
  ⟨[⟨1, 0x5c00963⟩], 1998⟩,
  ⟨[⟨1, 0x5c00963⟩], 2063⟩,
  ⟨[⟨1, 0x5c00963⟩], 2128⟩,
  ⟨[⟨1, 0x5c00963⟩], 2193⟩,
  ⟨[⟨1, 0x5c00963⟩], 2258⟩,
  ⟨[⟨1, 0x5c00963⟩], 2323⟩,
  ⟨[⟨1, 0x5d00964⟩], 2002⟩,
  ⟨[⟨1, 0x5d00964⟩], 2067⟩]

private theorem payload6_pass : checkPacked original 16283 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 16283 16299 :=
  checkPacked_advances payload6_pass

private def payload7 : List PackedStep := [
  ⟨[⟨1, 0x5d00964⟩], 2132⟩,
  ⟨[⟨1, 0x5d00964⟩], 2197⟩,
  ⟨[⟨1, 0x5d00964⟩], 2262⟩,
  ⟨[⟨1, 0x5d00964⟩], 2327⟩,
  ⟨[⟨1, 0x5e00965⟩], 2006⟩,
  ⟨[⟨1, 0x5e00965⟩], 2071⟩,
  ⟨[⟨1, 0x5e00965⟩], 2136⟩,
  ⟨[⟨1, 0x5e00965⟩], 2201⟩,
  ⟨[⟨1, 0x5e00965⟩], 2266⟩,
  ⟨[⟨1, 0x5e00965⟩], 2331⟩,
  ⟨[⟨1, 0x5f00966⟩], 2010⟩,
  ⟨[⟨1, 0x5f00966⟩], 2075⟩,
  ⟨[⟨1, 0x5f00966⟩], 2140⟩,
  ⟨[⟨1, 0x5f00966⟩], 2205⟩,
  ⟨[⟨1, 0x5f00966⟩], 2270⟩,
  ⟨[⟨1, 0x5f00966⟩], 2335⟩]

private theorem payload7_pass : checkPacked original 16299 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 16299 16315 :=
  checkPacked_advances payload7_pass

theorem advances : PivotRup.Advances original 16187 16315 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.Part002
