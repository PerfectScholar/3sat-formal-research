import ResidualCoupledRootedTrie4096Data
import ResidualRupSharedPairs

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Rules002

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def rule192 : CertifiedRule original :=
  certifyPair original (2110, (1423, false)) (4352, (173, false))
    ⟨4352, ⟨[(175, true), (1577, true)], [(1423, true), (173, true)]⟩⟩ (by decide +kernel)

def rule193 : CertifiedRule original :=
  certifyPair original (2102, (1419, false)) (6715, (169, false))
    ⟨6715, ⟨[(171, true), (1815, true)], [(1419, true), (169, true)]⟩⟩ (by decide +kernel)

def rule194 : CertifiedRule original :=
  certifyPair original (18309, (3104, false)) (19091, (2768, false))
    ⟨19091, ⟨[(353, false)], [(3104, true), (2768, true)]⟩⟩ (by decide +kernel)

def rule195 : CertifiedRule original :=
  certifyPair original (19382, (2559, true)) (19528, (2562, true))
    ⟨19528, ⟨[(1577, true), (1815, true)], [(2559, false), (2562, false)]⟩⟩ (by decide +kernel)

def rule196 : CertifiedRule original :=
  certifyPair original (11392, (2558, false)) (19527, (2992, false))
    ⟨19527, ⟨[(2559, false), (2562, false), (1577, true), (1815, true)], [(2558, true), (2992, true)]⟩⟩ (by decide +kernel)

def rule197 : CertifiedRule original :=
  certifyPair original (19525, (2712, false)) (4360, (189, false))
    ⟨19525, ⟨[(1577, true), (1815, true)], [(2712, true), (189, true)]⟩⟩ (by decide +kernel)

def rule198 : CertifiedRule original :=
  certifyPair original (19530, (2476, true)) (10359, (2480, true))
    ⟨19530, ⟨[(1577, true), (1815, true), (371, false)], [(2476, false), (2480, false)]⟩⟩ (by decide +kernel)

def rule199 : CertifiedRule original :=
  certifyPair original (16434, (2474, false)) (19531, (2492, true))
    ⟨19531, ⟨[(2476, false), (2480, false), (1577, true), (1815, true)], [(2474, true), (2492, false)]⟩⟩ (by decide +kernel)

def rule200 : CertifiedRule original :=
  certifyPair original (10591, (2494, true)) (16450, (2488, false))
    ⟨16450, ⟨[(371, false), (2492, false)], [(2494, false), (2488, true)]⟩⟩ (by decide +kernel)

def rule201 : CertifiedRule original :=
  certifyPair original (10931, (2515, true)) (19382, (2559, true))
    ⟨19382, ⟨[(371, false), (1577, true), (1815, true)], [(2515, false), (2559, false)]⟩⟩ (by decide +kernel)

def rule202 : CertifiedRule original :=
  certifyPair original (19528, (2562, true)) (11392, (2558, false))
    ⟨19528, ⟨[(1577, true), (1815, true), (2559, false)], [(2562, false), (2558, true)]⟩⟩ (by decide +kernel)

def rule203 : CertifiedRule original :=
  certifyPair original (19527, (2992, false)) (19525, (2712, false))
    ⟨19527, ⟨[(1577, true), (1815, true)], [(2992, true), (2712, true)]⟩⟩ (by decide +kernel)

def rule204 : CertifiedRule original :=
  certifyPair original (2207, (1471, false)) (2272, (1503, false))
    ⟨2272, ⟨[(191, true)], [(1471, true), (1503, true)]⟩⟩ (by decide +kernel)

def rule205 : CertifiedRule original :=
  certifyPair original (2155, (1445, false)) (2220, (1477, false))
    ⟨2220, ⟨[(165, true)], [(1445, true), (1477, true)]⟩⟩ (by decide +kernel)

def rule206 : CertifiedRule original :=
  certifyPair original (2159, (1447, false)) (2224, (1479, false))
    ⟨2224, ⟨[(167, true)], [(1447, true), (1479, true)]⟩⟩ (by decide +kernel)

def rule207 : CertifiedRule original :=
  certifyPair original (2171, (1453, false)) (2236, (1485, false))
    ⟨2236, ⟨[(173, true)], [(1453, true), (1485, true)]⟩⟩ (by decide +kernel)

def rule208 : CertifiedRule original :=
  certifyPair original (2175, (1455, false)) (2240, (1487, false))
    ⟨2240, ⟨[(175, true)], [(1455, true), (1487, true)]⟩⟩ (by decide +kernel)

def rule209 : CertifiedRule original :=
  certifyPair original (2187, (1461, false)) (2252, (1493, false))
    ⟨2252, ⟨[(181, true)], [(1461, true), (1493, true)]⟩⟩ (by decide +kernel)

def rule210 : CertifiedRule original :=
  certifyPair original (2191, (1463, false)) (2256, (1495, false))
    ⟨2256, ⟨[(183, true)], [(1463, true), (1495, true)]⟩⟩ (by decide +kernel)

def rule211 : CertifiedRule original :=
  certifyPair original (2203, (1469, false)) (2268, (1501, false))
    ⟨2268, ⟨[(189, true)], [(1469, true), (1501, true)]⟩⟩ (by decide +kernel)

def rule212 : CertifiedRule original :=
  certifyPair original (11650, (2586, false)) (19530, (2476, true))
    ⟨19530, ⟨[(2588, false), (2592, false), (1577, true), (1815, true)], [(2586, true), (2476, false)]⟩⟩ (by decide +kernel)

def rule213 : CertifiedRule original :=
  certifyPair original (10359, (2480, true)) (16434, (2474, false))
    ⟨16434, ⟨[(371, false), (2476, false)], [(2480, false), (2474, true)]⟩⟩ (by decide +kernel)

def rule214 : CertifiedRule original :=
  certifyPair original (19531, (2492, true)) (10591, (2494, true))
    ⟨19531, ⟨[(1577, true), (1815, true), (371, false)], [(2492, false), (2494, false)]⟩⟩ (by decide +kernel)

def rule215 : CertifiedRule original :=
  certifyPair original (16450, (2488, false)) (18434, (3160, false))
    ⟨18434, ⟨[(2492, false), (2494, false), (371, false)], [(2488, true), (3160, true)]⟩⟩ (by decide +kernel)

def rule216 : CertifiedRule original :=
  certifyPair original (19542, (243, false)) (2054, (1395, false))
    ⟨19542, ⟨[(371, false), (1577, true), (1815, true)], [(243, true), (1395, true)]⟩⟩ (by decide +kernel)

def rule217 : CertifiedRule original :=
  certifyPair original (19538, (2628, false)) (19536, (2656, false))
    ⟨19538, ⟨[(289, true), (1427, true), (1491, true), (1459, true), (1501, true), (1469, true), (1437, true), (1495, true), (1463, true), (1431, true), (1493, true), (1461, true), (1429, true), (1487, true), (1455, true), (1423, true), (1485, true), (1453, true), (1421, true), (1479, true), (1447, true), (1415, true), (1477, true), (1445, true), (1413, true), (1503, true), (1471, true), (1439, true), (1815, true)], [(2628, true), (2656, true)]⟩⟩ (by decide +kernel)

def rule218 : CertifiedRule original :=
  certifyPair original (19041, (2740, false)) (18971, (2684, false))
    ⟨19041, ⟨[(297, false)], [(2740, true), (2684, true)]⟩⟩ (by decide +kernel)

def rule219 : CertifiedRule original :=
  certifyPair original (18199, (3048, false)) (17992, (2936, false))
    ⟨18199, ⟨[(297, false)], [(3048, true), (2936, true)]⟩⟩ (by decide +kernel)

def rule220 : CertifiedRule original :=
  certifyPair original (17786, (2824, false)) (18901, (2628, false))
    ⟨18901, ⟨[(297, false)], [(2824, true), (2628, true)]⟩⟩ (by decide +kernel)

def rule221 : CertifiedRule original :=
  certifyPair original (4346, (159, false)) (1882, (1311, false))
    ⟨4346, ⟨[(1576, true)], [(159, true), (1311, true)]⟩⟩ (by decide +kernel)

def rule222 : CertifiedRule original :=
  certifyPair original (4344, (157, false)) (1878, (1309, false))
    ⟨4344, ⟨[(1576, true)], [(157, true), (1309, true)]⟩⟩ (by decide +kernel)

def rule223 : CertifiedRule original :=
  certifyPair original (4340, (149, false)) (1862, (1301, false))
    ⟨4340, ⟨[(1576, true)], [(149, true), (1301, true)]⟩⟩ (by decide +kernel)

def rule224 : CertifiedRule original :=
  certifyPair original (4338, (143, false)) (1850, (1295, false))
    ⟨4338, ⟨[(1576, true)], [(143, true), (1295, true)]⟩⟩ (by decide +kernel)

def rule225 : CertifiedRule original :=
  certifyPair original (4336, (141, false)) (1846, (1293, false))
    ⟨4336, ⟨[(1576, true)], [(141, true), (1293, true)]⟩⟩ (by decide +kernel)

def rule226 : CertifiedRule original :=
  certifyPair original (4342, (151, false)) (1866, (1303, false))
    ⟨4342, ⟨[(1576, true)], [(151, true), (1303, true)]⟩⟩ (by decide +kernel)

def rule227 : CertifiedRule original :=
  certifyPair original (4332, (133, false)) (1830, (1285, false))
    ⟨4332, ⟨[(1576, true)], [(133, true), (1285, true)]⟩⟩ (by decide +kernel)

def rule228 : CertifiedRule original :=
  certifyPair original (4334, (135, false)) (1834, (1287, false))
    ⟨4334, ⟨[(1576, true)], [(135, true), (1287, true)]⟩⟩ (by decide +kernel)

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Rules002
