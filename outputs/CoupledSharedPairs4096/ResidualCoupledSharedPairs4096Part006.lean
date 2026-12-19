import ResidualCoupledSharedPairs4096Table

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part006

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List SharedStep := [
  ⟨[.single 10209 (307, false), .single 1794 (1267, false), .single 10211 (311, false), .single 1802 (1271, false), .single 10215 (319, false), .single 1818 (1279, false), .single 10213 (315, false), .single 1810 (1275, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 4572 (153, false), .single 4576 (157, false), .single 1805 (1273, false), .single 1813 (1277, false)], 17261⟩,
  ⟨[.single 18901 (2628, false), .single 17786 (2824, false), .single 17992 (2936, false), .single 18971 (2684, false)], 16627⟩,
  ⟨[.single 4568 (141, false), .single 19771 (1261, true)], 1781⟩,
  ⟨[.single 880 (817, false), .single 1660 (1201, false), .single 10177 (243, false), .single 1664 (1203, false), .single 884 (819, false), .single 10181 (251, false), .single 1680 (1211, false), .single 900 (827, false), .single 10183 (255, false), .single 1688 (1215, false), .single 908 (831, false), .single 10175 (239, false), .single 1656 (1199, false), .single 876 (815, false), .single 10179 (247, false), .single 1672 (1207, false), .single 892 (823, false), .single 10173 (235, false), .single 1648 (1195, false), .single 868 (811, false), .single 10171 (231, false), .single 1640 (1191, false), .single 860 (807, false), .single 888 (821, false), .single 1668 (1205, false), .single 17207 (805, true), .single 17253 (1189, true), .single 855 (69, true), .single 1635 (133, true), .single 5747 (1707, true)], 19310⟩,
  ⟨[.single 10209 (307, false), .single 1404 (1075, false), .single 10211 (311, false), .single 1412 (1079, false), .single 10215 (319, false), .single 1428 (1087, false), .single 10213 (315, false), .single 1420 (1083, false), .single 10207 (303, false), .single 1396 (1071, false), .single 10205 (299, false), .single 1388 (1067, false), .single 10203 (295, false), .single 1380 (1063, false), .single 4324 (117, false), .single 4320 (109, false), .single 4328 (125, false), .single 1407 (1077, false), .single 1391 (1069, false), .single 1423 (1085, false)], 17238⟩,
  ⟨[.single 10205 (299, false), .single 998 (875, false), .single 4540 (89, false), .single 19761 (889, true)], 1025⟩,
  ⟨[.single 10209 (307, false), .single 1794 (1267, false), .single 10211 (311, false), .single 1802 (1271, false), .single 10215 (319, false), .single 1818 (1279, false), .single 10213 (315, false), .single 1810 (1275, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 7337 (153, false), .single 7341 (157, false), .single 1805 (1273, false), .single 1813 (1277, false)], 17261⟩,
  ⟨[.single 10209 (307, false), .single 1794 (1267, false), .single 10211 (311, false), .single 1802 (1271, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 4804 (153, false), .single 19740 (1273, true)], 1805⟩,
  ⟨[.single 10209 (307, false), .single 1014 (883, false), .single 10211 (311, false), .single 1022 (887, false), .single 10215 (319, false), .single 1038 (895, false), .single 10213 (315, false), .single 1030 (891, false), .single 10207 (303, false), .single 1006 (879, false), .single 10205 (299, false), .single 998 (875, false), .single 10203 (295, false), .single 990 (871, false), .single 5306 (77, false), .single 5310 (93, false), .single 1001 (877, false), .single 1033 (893, false)], 17215⟩,
  ⟨[.single 6833 (1828, true), .single 19729 (1823, true)], 6862⟩,
  ⟨[.single 7069 (1854, true), .single 4768 (1602, true), .single 4784 (1603, true), .single 19731 (1599, true)], 4843⟩,
  ⟨[.single 6963 (1842, true), .single 5263 (1653, true), .single 6711 (1814, true), .single 6986 (1837, false), .single 5285 (1648, false), .single 6734 (1809, false)], 19331⟩,
  ⟨[.single 10209 (307, false), .single 1794 (1267, false), .single 10211 (311, false), .single 1802 (1271, false), .single 10215 (319, false), .single 1818 (1279, false), .single 10213 (315, false), .single 1810 (1275, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 5576 (153, false), .single 5578 (157, false), .single 5574 (141, false), .single 1805 (1273, false), .single 1813 (1277, false), .single 1781 (1261, false)], 17261⟩,
  ⟨[.single 7321 (1882, true), .single 10209 (307, false), .single 1794 (1267, false), .single 10211 (311, false), .single 1802 (1271, false), .single 10215 (319, false), .single 1818 (1279, false), .single 10213 (315, false), .single 1810 (1275, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 19777 (1884, true), .single 19778 (1604, true), .single 7362 (1879, false), .single 4845 (1599, false), .single 19692 (153, false), .single 1805 (1273, false)], 17261⟩,
  ⟨[.single 6191 (1756, true), .single 4772 (1602, true), .single 5247 (1651, true), .single 6443 (1784, true), .single 6695 (1812, true), .single 6947 (1840, true), .single 6227 (1753, false), .single 4843 (1599, false), .single 5282 (1648, false), .single 6479 (1781, false), .single 6731 (1809, false), .single 6983 (1837, false)], 19335⟩,
  ⟨[.single 19784 (1602, false)], 4772⟩]

private theorem payload0_pass : checkShared table 19771 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 19771 19787 :=
  checkShared_advances payload0_pass

private def payload1 : List SharedStep := [
  ⟨[.single 4772 (1602, true), .single 6443 (1784, true), .single 6695 (1812, true), .single 6947 (1840, true), .single 7321 (1882, true), .single 4844 (1599, false), .single 6479 (1781, false), .single 6731 (1809, false), .single 6983 (1837, false), .single 7361 (1879, false)], 19335⟩,
  ⟨[.single 17600 (2145, false), .single 17524 (2089, false), .single 17309 (1914, false), .single 17078 (2411, false), .single 16951 (2285, false), .single 16894 (2229, false), .single 17704 (2215, false), .single 17022 (2355, false), .single 17390 (1977, false), .single 6207 (1758, true), .single 6199 (1757, true), .single 6955 (1841, true), .single 6703 (1813, true), .single 7329 (1883, true), .single 6230 (1753, false), .single 19782 (1879, true)], 7364⟩,
  ⟨[.single 5775 (1710, true), .single 7286 (1878, true), .single 5791 (1704, false), .single 7303 (1872, false)], 19332⟩,
  ⟨[.single 18829 (1592, false), .single 17689 (2208, false), .single 17440 (2026, false), .single 5765 (1709, true), .single 5749 (1707, true), .single 19375 (1704, true)], 5787⟩,
  ⟨[.single 4564 (137, false), .single 19773 (1257, true)], 1773⟩,
  ⟨[.single 7203 (1869, true), .single 5505 (1680, true), .single 6951 (1841, true), .single 17060 (2397, false), .single 17504 (2082, false), .single 7238 (1865, false), .single 5537 (1676, false), .single 6983 (1837, false)], 19307⟩,
  ⟨[.single 5326 (1660, true), .single 19689 (1655, true)], 5350⟩,
  ⟨[.single 17592 (2145, false), .single 17518 (2089, false), .single 17074 (2411, false), .single 17696 (2215, false), .single 5247 (1651, true), .single 6451 (1785, true), .single 6955 (1841, true), .single 6703 (1813, true), .single 5255 (1652, true), .single 7329 (1883, true), .single 4788 (1603, true), .single 5282 (1648, false)], 19787⟩,
  ⟨[.single 5322 (1660, true), .single 19780 (1655, true)], 5350⟩,
  ⟨[.single 10243 (375, false), .single 1152 (951, false), .single 10247 (383, false), .single 1168 (959, false), .single 10237 (363, false), .single 1128 (939, false), .single 10239 (367, false), .single 1136 (943, false), .single 10235 (359, false), .single 1120 (935, false), .single 10245 (379, false), .single 1160 (955, false), .single 11949 (369, false), .single 11951 (373, false), .single 11955 (381, false), .single 1140 (945, false), .single 1148 (949, false), .single 1164 (957, false)], 17223⟩,
  ⟨[.single 4314 (95, false), .single 842 (799, false), .single 4312 (93, false), .single 838 (797, false), .single 4306 (79, false), .single 810 (783, false), .single 4304 (77, false), .single 806 (781, false), .single 4300 (69, false), .single 790 (773, false), .single 4308 (85, false), .single 822 (789, false), .single 4310 (87, false), .single 826 (791, false), .single 4302 (71, false), .single 794 (775, false), .single 11342 (193, false), .single 11346 (209, false), .single 11349 (219, false), .single 11345 (203, false), .single 11348 (217, false), .single 11343 (195, false), .single 11344 (201, false), .single 11347 (211, false), .single 815 (785, false), .single 835 (795, false), .single 803 (779, false), .single 831 (793, false), .single 799 (777, false), .single 819 (787, false)], 17203⟩,
  ⟨[.single 11342 (193, false), .single 11346 (209, false), .single 11349 (219, false), .single 11345 (203, false), .single 11348 (217, false), .single 11343 (195, false), .single 11344 (201, false), .single 11347 (211, false), .single 19797 (1574, true), .single 1205 (977, false), .single 1225 (987, false), .single 1193 (971, false), .single 1221 (985, false), .single 1189 (969, false), .single 1209 (979, false), .single 4380 (1575, false), .single 4324 (117, false), .single 4326 (119, false), .single 4318 (103, false), .single 4316 (101, false), .single 4320 (109, false), .single 4322 (111, false), .single 4328 (125, false), .single 4330 (127, false), .single 1212 (981, false), .single 1216 (983, false), .single 1184 (967, false), .single 1180 (965, false), .single 1196 (973, false), .single 1200 (975, false), .single 1228 (989, false), .single 1232 (991, false)], 17226⟩,
  ⟨[.single 10209 (307, false), .single 1404 (1075, false), .single 10207 (303, false), .single 1396 (1071, false), .single 10205 (299, false), .single 1388 (1067, false), .single 10203 (295, false), .single 1380 (1063, false), .single 4784 (117, false), .single 19742 (1077, true)], 1407⟩,
  ⟨[.single 10177 (243, false), .single 1274 (1011, false), .single 10181 (251, false), .single 1290 (1019, false), .single 10183 (255, false), .single 1298 (1023, false), .single 10175 (239, false), .single 1266 (1007, false), .single 10179 (247, false), .single 1282 (1015, false), .single 10173 (235, false), .single 1258 (1003, false), .single 10171 (231, false), .single 1250 (999, false), .single 4997 (97, false), .single 4998 (101, false), .single 4999 (105, false), .single 5000 (109, false), .single 5001 (113, false), .single 5002 (117, false), .single 5003 (121, false), .single 5004 (125, false), .single 1245 (997, false), .single 1253 (1001, false), .single 1261 (1005, false), .single 1269 (1009, false), .single 1277 (1013, false), .single 1285 (1017, false), .single 1293 (1021, false)], 17228⟩,
  ⟨[.single 4804 (1604, true), .single 19782 (1599, true)], 4846⟩,
  ⟨[.single 4312 (93, false), .single 1098 (925, false), .single 4306 (79, false), .single 1070 (911, false), .single 4304 (77, false), .single 1066 (909, false), .single 4300 (69, false), .single 1050 (901, false), .single 4308 (85, false), .single 1082 (917, false), .single 4302 (71, false), .single 1054 (903, false), .single 10683 (331, false), .single 10681 (329, false), .single 10691 (347, false), .single 1063 (907, false), .single 1059 (905, false), .single 1095 (923, false)], 19643⟩]

private theorem payload1_pass : checkShared table 19787 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 19787 19803 :=
  checkShared_advances payload1_pass

private def payload2 : List SharedStep := [
  ⟨[.single 19061 (2768, false), .single 18957 (2684, false), .single 18293 (3104, false), .single 18192 (3048, false), .single 17986 (2936, false), .single 17780 (2824, false), .single 10749 (2504, true), .single 10813 (2508, true), .single 11382 (2564, true), .single 10581 (2494, true), .single 10349 (2480, true), .single 11634 (2592, true), .single 16456 (2502, false)], 19257⟩,
  ⟨[.single 10209 (307, false), .single 1794 (1267, false), .single 10213 (315, false), .single 1810 (1275, false), .single 10207 (303, false), .single 1786 (1263, false), .single 10205 (299, false), .single 1778 (1259, false), .single 10203 (295, false), .single 1770 (1255, false), .single 4336 (141, false), .single 4340 (149, false), .single 4344 (157, false), .single 1781 (1261, false), .single 1797 (1269, false), .single 1813 (1277, false)], 19590⟩,
  ⟨[.single 10177 (243, false), .single 884 (819, false), .single 10181 (251, false), .single 900 (827, false), .single 10183 (255, false), .single 908 (831, false), .single 10175 (239, false), .single 876 (815, false), .single 10179 (247, false), .single 892 (823, false), .single 10173 (235, false), .single 868 (811, false), .single 10171 (231, false), .single 860 (807, false), .single 10757 (233, false), .single 10753 (229, false), .single 864 (809, false), .single 856 (805, false)], 17207⟩,
  ⟨[.single 10209 (307, false), .single 1404 (1075, false), .single 10211 (311, false), .single 1412 (1079, false), .single 10215 (319, false), .single 1428 (1087, false), .single 10213 (315, false), .single 1420 (1083, false), .single 10207 (303, false), .single 1396 (1071, false), .single 10205 (299, false), .single 1388 (1067, false), .single 10203 (295, false), .single 1380 (1063, false), .single 5316 (117, false), .single 5318 (125, false), .single 1407 (1077, false), .single 1423 (1085, false)], 17238⟩,
  ⟨[.single 7097 (1857, true), .single 7073 (1854, true), .single 19682 (1851, true)], 7111⟩,
  ⟨[.single 18801 (1578, false), .single 17095 (2425, false), .single 17545 (2096, false), .single 17673 (2201, false), .single 5515 (1681, true), .single 7207 (1869, true), .single 5507 (1680, true), .single 6766 (1820, true), .single 19650 (1676, true)], 5537⟩,
  ⟨[.single 5314 (109, false), .single 19806 (1069, true)], 1391⟩,
  ⟨[.single 11350 (2560, true), .single 11368 (2562, true), .single 11396 (2558, false), .single 10285 (2476, true), .single 10321 (2478, true), .single 16432 (2474, false), .single 10749 (2504, true), .single 10789 (2506, true), .single 16454 (2502, false), .single 19061 (2768, false), .single 18293 (3104, false), .single 18192 (3048, false), .single 11602 (2588, true), .single 10517 (2490, true), .single 10561 (2492, true), .single 11624 (2590, true), .single 16443 (2488, false), .single 11648 (2586, false)], 19389⟩,
  ⟨[.single 5263 (1653, true), .single 6711 (1814, true), .single 5285 (1648, false), .single 6734 (1809, false)], 19332⟩,
  ⟨[.single 10177 (243, false), .single 1274 (1011, false), .single 10181 (251, false), .single 1290 (1019, false), .single 10183 (255, false), .single 1298 (1023, false), .single 10175 (239, false), .single 1266 (1007, false), .single 10179 (247, false), .single 1282 (1015, false), .single 10173 (235, false), .single 1258 (1003, false), .single 10171 (231, false), .single 1250 (999, false), .single 10757 (233, false), .single 10753 (229, false), .single 1254 (1001, false), .single 1246 (997, false)], 17230⟩,
  ⟨[.single 10243 (375, false), .single 1932 (1335, false), .single 10247 (383, false), .single 1948 (1343, false), .single 10237 (363, false), .single 1908 (1323, false), .single 10239 (367, false), .single 1916 (1327, false), .single 10235 (359, false), .single 1900 (1319, false), .single 10245 (379, false), .single 1940 (1339, false), .single 11636 (357, false), .single 11640 (373, false), .single 1896 (1317, false), .single 1928 (1333, false)], 17269⟩,
  ⟨[.single 11638 (369, false), .single 19813 (1329, true)], 1920⟩,
  ⟨[.single 5247 (1651, true), .single 6695 (1812, true), .single 5283 (1648, false), .single 6732 (1809, false)], 19789⟩,
  ⟨[.single 10939 (379, false), .single 10929 (369, false), .single 10937 (377, false), .single 1160 (955, false), .single 1140 (945, false), .single 1156 (953, false)], 17223⟩,
  ⟨[.single 10705 (2501, true), .single 11701 (2599, true), .single 10729 (2495, false), .single 11718 (2593, false)], 19233⟩,
  ⟨[.single 10707 (379, false), .single 10697 (361, false), .single 10699 (363, false), .single 1550 (1147, false), .single 1514 (1129, false), .single 1518 (1131, false)], 17246⟩]

private theorem payload2_pass : checkShared table 19803 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 19803 19819 :=
  checkShared_advances payload2_pass

private def payload3 : List SharedStep := [
  ⟨[.single 18900 (2628, false), .single 18663 (3321, false), .single 18580 (3265, false), .single 18475 (3195, false), .single 18389 (3139, false), .single 18372 (3125, false), .single 18222 (3055, false), .single 18119 (2999, false), .single 18017 (2943, false), .single 17913 (2887, false), .single 17785 (2824, false), .single 13446 (2793, true), .single 13072 (2751, true), .single 12820 (2723, true), .single 12568 (2695, true), .single 12316 (2667, true), .single 11937 (2625, true), .single 11669 (2595, true), .single 11921 (2623, true), .single 12300 (2665, true), .single 12552 (2693, true), .single 12804 (2721, true), .single 13056 (2749, true), .single 13430 (2791, true), .single 11711 (2593, false), .single 11963 (2621, false), .single 12341 (2663, false), .single 12593 (2691, false), .single 12845 (2719, false), .single 13097 (2747, false), .single 13475 (2789, false)], 16639⟩,
  ⟨[.shared 194, .shared 5, .single 19026 (2712, false), .single 17897 (2880, false), .single 18948 (2656, false), .single 11634 (2592, true), .single 10581 (2494, true), .single 10525 (2490, true), .single 11606 (2588, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19454⟩,
  ⟨[.single 10657 (281, false), .single 10659 (283, false), .single 1351 (1049, false), .single 1355 (1051, false)], 17233⟩,
  ⟨[.single 10939 (379, false), .single 10929 (369, false), .single 10937 (377, false), .single 1550 (1147, false), .single 1530 (1137, false), .single 1546 (1145, false)], 17246⟩,
  ⟨[.single 10873 (2511, true), .single 19819 (2509, true)], 10958⟩,
  ⟨[.single 19061 (2768, false), .single 18293 (3104, false), .single 18192 (3048, false), .single 11602 (2588, true), .single 10517 (2490, true), .single 10593 (2494, true), .single 11640 (2592, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19389⟩,
  ⟨[.single 19061 (2768, false), .single 18293 (3104, false), .single 18192 (3048, false), .single 11602 (2588, true), .single 10517 (2490, true), .single 10595 (2494, true), .single 11641 (2592, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19389⟩,
  ⟨[.single 7268 (1876, true), .single 5758 (1708, true), .single 7298 (1872, false), .single 5786 (1704, false)], 19332⟩,
  ⟨[.single 10705 (377, false), .single 19818 (1145, true)], 1546⟩,
  ⟨[.single 18652 (3314, false), .single 18570 (3258, false), .single 18349 (3118, false), .single 13383 (2786, true), .single 13399 (2788, true), .single 12328 (2669, true), .single 12832 (2725, true), .single 11697 (2599, true), .single 13419 (2782, false), .single 12348 (2663, false), .single 12852 (2719, false), .single 11718 (2593, false)], 16631⟩,
  ⟨[.single 10177 (243, false), .single 884 (819, false), .single 10181 (251, false), .single 900 (827, false), .single 10183 (255, false), .single 908 (831, false), .single 10175 (239, false), .single 876 (815, false), .single 10179 (247, false), .single 892 (823, false), .single 10173 (235, false), .single 868 (811, false), .single 10171 (231, false), .single 860 (807, false), .single 5499 (85, false), .single 5495 (69, false), .single 5494 (67, false), .single 887 (821, false), .single 855 (805, false)], 17204⟩,
  ⟨[.single 4788 (1603, true), .single 19788 (1599, true)], 4843⟩,
  ⟨[.single 19092 (2768, false), .single 18310 (3104, false)], 16627⟩,
  ⟨[.single 5500 (1679, true), .single 6760 (1819, true), .single 7201 (1868, true), .single 5535 (1676, false), .single 6795 (1816, false), .single 7236 (1865, false)], 19306⟩,
  ⟨[.single 10177 (243, false), .single 1664 (1203, false), .single 10181 (251, false), .single 1680 (1211, false), .single 10183 (255, false), .single 1688 (1215, false), .single 10175 (239, false), .single 1656 (1199, false), .single 10179 (247, false), .single 1672 (1207, false), .single 10173 (235, false), .single 1648 (1195, false), .single 10171 (231, false), .single 1640 (1191, false), .single 11608 (245, false), .single 11604 (229, false), .single 1668 (1205, false), .single 1636 (1189, false)], 17253⟩,
  ⟨[.single 17711 (2215, false), .single 17640 (2159, false), .single 17463 (2033, false), .single 17330 (1921, false), .single 17113 (2439, false), .single 17025 (2355, false), .single 16969 (2299, false), .single 16912 (2243, false), .single 7097 (1857, true), .single 5965 (1731, true), .single 5957 (1730, true), .single 6837 (1828, true), .single 7089 (1856, true), .single 5980 (1725, false), .single 6862 (1823, false), .single 7114 (1851, false)], 19315⟩]

private theorem payload3_pass : checkShared table 19819 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 19819 19835 :=
  checkShared_advances payload3_pass

private def payload4 : List SharedStep := [
  ⟨[.single 10177 (243, false), .single 884 (819, false), .single 10181 (251, false), .single 900 (827, false), .single 10183 (255, false), .single 908 (831, false), .single 10175 (239, false), .single 876 (815, false), .single 10179 (247, false), .single 892 (823, false), .single 10173 (235, false), .single 868 (811, false), .single 10171 (231, false), .single 860 (807, false), .single 11606 (241, false), .single 11604 (229, false), .single 880 (817, false), .single 856 (805, false)], 17207⟩,
  ⟨[.single 17634 (2159, false), .single 7085 (1856, true), .single 7077 (1855, true), .single 19808 (1851, true)], 7112⟩,
  ⟨[.single 7349 (1885, true), .single 7341 (1884, true), .single 19834 (1879, true)], 7366⟩,
  ⟨[.single 10177 (243, false), .single 884 (819, false), .single 10181 (251, false), .single 900 (827, false), .single 10183 (255, false), .single 908 (831, false), .single 10175 (239, false), .single 876 (815, false), .single 10179 (247, false), .single 892 (823, false), .single 10173 (235, false), .single 868 (811, false), .single 10171 (231, false), .single 860 (807, false), .single 5935 (69, false), .single 5937 (77, false), .single 5941 (93, false), .single 855 (805, false), .single 871 (813, false), .single 903 (829, false)], 17207⟩,
  ⟨[.single 5939 (85, false), .single 19838 (821, true)], 887⟩,
  ⟨[.single 18781 (1578, false), .single 5499 (1679, true), .single 5508 (1680, true), .single 19662 (1676, true)], 5534⟩,
  ⟨[.single 10697 (361, false), .single 10699 (363, false), .single 1124 (937, false), .single 1128 (939, false)], 17223⟩,
  ⟨[.single 13324 (2779, true), .single 13308 (2777, true), .single 13349 (2775, false), .single 13194 (2765, true), .single 13178 (2763, true), .single 13223 (2761, false), .single 12883 (2730, true), .single 12867 (2728, true), .single 12908 (2726, false), .single 11624 (2590, true), .single 11608 (2588, true), .single 11648 (2586, false), .single 10869 (2511, true), .single 10409 (2483, true), .single 18689 (3335, false), .single 18270 (3069, false), .single 18144 (3006, false), .single 18324 (3111, false), .single 10935 (2515, true), .single 10475 (2487, true), .single 10958 (2509, false), .single 10494 (2481, false)], 19222⟩,
  ⟨[.single 10711 (383, false), .single 1948 (1343, false), .single 10709 (381, false), .single 1944 (1341, false), .single 10705 (377, false), .single 1936 (1337, false), .single 10703 (367, false), .single 1916 (1327, false), .single 10701 (365, false), .single 1912 (1325, false), .single 10699 (363, false), .single 1908 (1323, false), .single 10697 (361, false), .single 1904 (1321, false), .single 10707 (379, false), .single 1940 (1339, false), .single 4796 (145, false), .single 4802 (151, false), .single 4800 (149, false), .single 1919 (1329, false), .single 1931 (1335, false), .single 1927 (1333, false)], 17269⟩,
  ⟨[.single 10633 (2497, true), .single 19246 (2495, true)], 10726⟩,
  ⟨[.single 10177 (243, false), .single 1664 (1203, false), .single 10181 (251, false), .single 1680 (1211, false), .single 10183 (255, false), .single 1688 (1215, false), .single 10175 (239, false), .single 1656 (1199, false), .single 10179 (247, false), .single 1672 (1207, false), .single 10173 (235, false), .single 1648 (1195, false), .single 10171 (231, false), .single 1640 (1191, false), .single 4796 (145, false), .single 4804 (153, false), .single 4808 (157, false), .single 1659 (1201, false), .single 1675 (1209, false), .single 1683 (1213, false)], 17253⟩,
  ⟨[.single 7069 (1854, true), .single 4768 (1602, true), .single 4784 (1603, true), .single 19731 (1599, true)], 4844⟩,
  ⟨[.single 6703 (1813, true), .single 5255 (1652, true), .single 6734 (1809, false), .single 5285 (1648, false)], 19789⟩,
  ⟨[.single 4768 (1602, true), .single 4800 (1604, true), .single 19696 (1599, true)], 4843⟩,
  ⟨[.single 7069 (1854, true), .single 7085 (1856, true), .single 19848 (1851, true)], 7110⟩,
  ⟨[.single 1766 (1253, false), .single 1376 (1061, false), .single 986 (869, false), .single 10209 (307, false), .single 1014 (883, false), .single 10211 (311, false), .single 1022 (887, false), .single 10215 (319, false), .single 1038 (895, false), .single 10213 (315, false), .single 1030 (891, false), .single 10207 (303, false), .single 1006 (879, false), .single 10205 (299, false), .single 998 (875, false), .single 10203 (295, false), .single 990 (871, false), .single 5601 (1687, false), .single 5602 (1688, false), .single 5599 (1686, false), .single 5564 (105, false), .single 5566 (109, false), .single 5568 (121, false), .single 5576 (153, false), .single 5572 (137, false), .single 5556 (73, false), .single 5560 (89, false), .single 5562 (93, false), .single 5558 (77, false), .single 1383 (1065, false), .single 1391 (1069, false), .single 1415 (1081, false), .single 1805 (1273, false), .single 1773 (1257, false), .single 993 (873, false), .single 1025 (889, false), .single 1033 (893, false), .single 1001 (877, false), .single 19775 (1575, true), .single 19809 (1659, true), .single 19799 (1603, true), .single 19804 (1576, true), .single 19783 (1269, true), .single 17215 (885, true), .single 5349 (1655, false), .single 4382 (1571, false), .single 1797 (149, true), .single 1017 (85, true), .single 5826 (1716, true), .single 5810 (1714, true), .single 19849 (1711, true)], 5850⟩]

private theorem payload4_pass : checkShared table 19835 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 19835 19851 :=
  checkShared_advances payload4_pass

private def payload5 : List SharedStep := [
  ⟨[.single 10711 (383, false), .single 1558 (1151, false), .single 10709 (381, false), .single 1554 (1149, false), .single 10705 (377, false), .single 1546 (1145, false), .single 10703 (367, false), .single 1526 (1135, false), .single 10701 (365, false), .single 1522 (1133, false), .single 7014 (101, false), .single 7016 (103, false), .single 1505 (1125, false), .single 1509 (1127, false)], 19818⟩,
  ⟨[.single 10711 (383, false), .single 1558 (1151, false), .single 10709 (381, false), .single 1554 (1149, false), .single 10705 (377, false), .single 1546 (1145, false), .single 10703 (367, false), .single 1526 (1135, false), .single 10701 (365, false), .single 1522 (1133, false), .single 5503 (101, false), .single 5504 (103, false), .single 5505 (113, false), .single 5507 (117, false), .single 5508 (119, false), .single 1505 (1125, false), .single 1509 (1127, false), .single 1529 (1137, false), .single 1537 (1141, false), .single 1541 (1143, false)], 19818⟩,
  ⟨[.single 11098 (2532, true), .single 19810 (2530, true)], 11144⟩,
  ⟨[.shared 218, .shared 219, .shared 220, .single 11368 (2562, true), .single 10519 (2490, true), .single 11351 (2560, true), .single 11603 (2588, true), .single 18999 (2712, false), .single 18089 (2992, false), .single 19064 (2768, false), .single 18295 (3104, false), .single 16443 (2488, false), .single 11396 (2558, false), .single 11648 (2586, false)], 16627⟩,
  ⟨[.single 4796 (145, false), .single 4802 (151, false), .single 1659 (1201, false), .single 1671 (1207, false)], 17253⟩,
  ⟨[.single 4764 (81, false), .single 4766 (83, false), .single 879 (817, false), .single 883 (819, false)], 17207⟩,
  ⟨[.single 10407 (2483, true), .single 10639 (2497, true), .single 12172 (2651, true), .single 12424 (2679, true), .single 12617 (2700, true), .single 13121 (2756, true), .single 18528 (3230, false), .single 10494 (2481, false), .single 10726 (2495, false), .single 12217 (2649, false), .single 12469 (2677, false), .single 12658 (2698, false), .single 13160 (2754, false)], 16634⟩,
  ⟨[.single 12393 (2676, true), .single 10467 (2487, true), .single 12202 (2655, true), .single 13149 (2760, true), .single 18538 (3230, false), .single 19090 (2768, false), .single 18308 (3104, false), .single 18683 (3328, false), .single 18598 (3272, false), .single 12406 (2670, false), .single 10494 (2481, false), .single 12217 (2649, false), .single 13167 (2754, false)], 16630⟩,
  ⟨[.single 10089 (2464, true), .single 16428 (2466, false), .single 16586 (2543, true), .single 15917 (2467, false), .single 19041 (2740, false), .single 18652 (3314, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 10635 (2497, true), .single 11163 (2539, true), .single 12109 (2644, true), .single 12422 (2679, true), .single 12615 (2700, true), .single 10726 (2495, false), .single 11209 (2537, false), .single 12154 (2642, false), .single 12469 (2677, false), .single 12658 (2698, false)], 16632⟩,
  ⟨[.single 19041 (2740, false), .single 18652 (3314, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 10683 (2500, true), .single 12446 (2682, true), .single 10731 (2495, false), .single 12475 (2677, false)], 16632⟩,
  ⟨[.single 13399 (361, false), .single 13401 (363, false), .single 1514 (1129, false), .single 1518 (1131, false)], 17246⟩,
  ⟨[.single 11697 (361, false), .single 11698 (363, false), .single 1514 (1129, false), .single 1518 (1131, false)], 17246⟩,
  ⟨[.single 10217 (323, false), .single 10221 (331, false), .single 17242 (1099, true)], 1453⟩,
  ⟨[.single 12133 (2647, true), .single 19860 (2642, true)], 12160⟩,
  ⟨[.single 10635 (235, false), .single 10633 (233, false), .single 1258 (1003, false), .single 1254 (1001, false)], 17230⟩,
  ⟨[.shared 218, .single 18652 (3314, false), .single 18570 (3258, false), .single 18390 (3139, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 17992 (2936, false), .single 17914 (2887, false), .shared 220, .single 12816 (2723, true), .single 12312 (2667, true), .single 12320 (2668, true), .single 10681 (2500, true), .single 12824 (2724, true), .single 12347 (2663, false), .single 10725 (2495, false), .single 12851 (2719, false)], 16631⟩]

private theorem payload5_pass : checkShared table 19851 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 19851 19867 :=
  checkShared_advances payload5_pass

private def payload6 : List SharedStep := [
  ⟨[.single 17889 (2880, false), .single 18934 (2656, false), .single 11624 (2590, true), .single 10561 (2492, true), .shared 218, .shared 219, .shared 220, .single 11368 (2562, true), .single 10789 (2506, true), .single 10799 (2507, true), .single 10567 (2493, true), .single 11627 (2591, true), .single 11375 (2563, true), .single 19022 (2712, false), .single 18100 (2992, false), .single 19088 (2768, false), .single 18307 (3104, false), .single 16460 (2502, false), .single 16449 (2488, false), .single 11654 (2586, false), .single 11402 (2558, false)], 16627⟩,
  ⟨[.single 10869 (2511, true), .single 19213 (2509, true)], 10957⟩,
  ⟨[.shared 0, .shared 1, .single 18144 (3006, false), .single 18556 (3251, false), .single 17889 (2880, false), .single 18934 (2656, false), .single 18016 (2943, false), .single 18324 (3111, false), .single 13324 (2779, true), .single 12883 (2730, true), .single 12566 (2695, true), .single 11624 (2590, true), .single 10561 (2492, true), .single 12072 (2640, true), .single 12574 (2696, true), .single 10917 (2514, true), .single 10457 (2486, true), .single 12095 (2635, false), .single 12599 (2691, false), .single 10957 (2509, false), .single 10493 (2481, false)], 19173⟩,
  ⟨[.single 18759 (1564, false), .single 17580 (2138, false), .single 17523 (2089, false), .single 17069 (2404, false), .single 5252 (1652, true), .single 6701 (1813, true), .single 5243 (1651, true), .single 5749 (1707, true), .single 6691 (1812, true), .single 7258 (1875, true), .single 17010 (2348, false), .single 16890 (2229, false), .single 17298 (1914, false), .single 5282 (1648, false), .single 6731 (1809, false)], 19826⟩,
  ⟨[.single 10411 (247, false), .single 10401 (229, false), .single 1282 (1015, false), .single 1246 (997, false)], 17230⟩,
  ⟨[.single 10917 (2514, true), .single 11441 (2570, true), .single 10457 (2486, true), .single 10963 (2509, false), .single 11465 (2565, false), .single 10493 (2481, false)], 19716⟩,
  ⟨[.single 10321 (2478, true), .single 10335 (2479, true), .single 19867 (2474, true)], 16438⟩,
  ⟨[.single 11636 (357, false), .single 11641 (375, false), .single 1506 (1125, false), .single 1542 (1143, false)], 17246⟩,
  ⟨[.single 10459 (343, false), .single 10449 (325, false), .single 1477 (1111, false), .single 1441 (1093, false)], 17242⟩,
  ⟨[.single 10409 (245, false), .single 19871 (1013, true)], 1278⟩,
  ⟨[.single 11442 (343, false), .single 11437 (325, false), .single 1477 (1111, false), .single 1441 (1093, false)], 17242⟩,
  ⟨[.single 10521 (229, false), .single 10531 (247, false), .single 1246 (997, false), .single 1282 (1015, false)], 17230⟩,
  ⟨[.single 10869 (2511, true), .single 19213 (2509, true)], 10958⟩,
  ⟨[.single 10579 (343, false), .single 10569 (325, false), .single 1477 (1111, false), .single 1441 (1093, false)], 17242⟩,
  ⟨[.single 11608 (245, false), .single 11609 (247, false), .single 11604 (229, false), .single 1278 (1013, false), .single 1282 (1015, false), .single 1246 (997, false)], 17230⟩,
  ⟨[.single 10247 (2473, true), .single 12208 (2655, true), .single 10263 (2467, false), .single 12217 (2649, false)], 16642⟩]

private theorem payload6_pass : checkShared table 19867 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 19867 19883 :=
  checkShared_advances payload6_pass

private def payload7 : List SharedStep := [
  ⟨[.single 10245 (2473, true), .single 12145 (2648, true), .single 13090 (2753, true), .single 10263 (2467, false), .single 12160 (2642, false), .single 13105 (2747, false)], 16640⟩,
  ⟨[.single 12397 (2676, true), .single 10243 (2473, true), .single 12406 (2670, false), .single 10263 (2467, false)], 16636⟩,
  ⟨[.shared 26, .shared 27, .shared 28, .shared 29, .single 10467 (359, false), .single 10469 (365, false), .single 10471 (367, false), .single 10479 (383, false), .single 10477 (381, false), .single 10465 (357, false), .single 10475 (375, false), .single 10473 (373, false), .single 2290 (1511, false), .single 2302 (1517, false), .single 2306 (1519, false), .single 2338 (1535, false), .single 2334 (1533, false), .single 2286 (1509, false), .single 2322 (1527, false), .single 2318 (1525, false)], 17294⟩,
  ⟨[.single 4778 (95, false), .single 907 (831, false), .single 4774 (91, false), .single 899 (827, false), .single 4772 (89, false), .single 895 (825, false), .single 4770 (87, false), .single 891 (823, false), .single 10635 (235, false), .single 10637 (237, false), .single 10639 (239, false), .single 868 (811, false), .single 872 (813, false), .single 876 (815, false)], 19856⟩,
  ⟨[.single 12113 (2644, true), .single 13058 (2749, true), .single 12154 (2642, false), .single 13099 (2747, false)], 16640⟩,
  ⟨[.single 10687 (335, false), .single 1851 (1295, false), .single 10685 (333, false), .single 1847 (1293, false), .single 10681 (329, false), .single 1839 (1289, false), .single 10683 (331, false), .single 1843 (1291, false), .single 18306 (325, false), .single 18304 (327, false), .single 18307 (323, false), .single 1831 (1285, false), .single 1835 (1287, false)], 17265⟩,
  ⟨[.single 10245 (379, false), .single 10247 (383, false), .single 1550 (1147, false), .single 1558 (1151, false)], 17246⟩,
  ⟨[.single 11633 (343, false), .single 11627 (323, false), .single 11628 (325, false), .single 11632 (341, false), .single 1477 (1111, false), .single 1441 (1093, false), .single 1473 (1109, false)], 17242⟩,
  ⟨[.single 13198 (2765, true), .single 13178 (2763, true), .single 13223 (2761, false), .single 12570 (2695, true), .single 12550 (2693, true), .single 12593 (2691, false), .single 18924 (2656, false), .single 18685 (3335, false), .single 18550 (3251, false), .single 18397 (3146, false), .single 18316 (3111, false), .single 18136 (3006, false), .single 17881 (2880, false), .single 18501 (3209, false), .single 18271 (3069, false), .single 18019 (2943, false), .single 10919 (2514, true), .single 12893 (2731, true), .single 13334 (2780, true)], 19149⟩,
  ⟨[.single 12710 (2711, true), .single 19883 (2705, true)], 12727⟩,
  ⟨[.single 13308 (245, false), .single 13310 (247, false), .single 1278 (1013, false), .single 1282 (1015, false)], 17230⟩,
  ⟨[.single 4766 (83, false), .single 883 (819, false), .single 4778 (95, false), .single 907 (831, false), .single 4774 (91, false), .single 899 (827, false), .single 4772 (89, false), .single 895 (825, false), .single 4764 (81, false), .single 879 (817, false), .single 4768 (85, false), .single 887 (821, false), .single 4770 (87, false), .single 891 (823, false), .single 12044 (229, false), .single 12046 (237, false), .single 856 (805, false), .single 872 (813, false)], 17207⟩,
  ⟨[.single 10709 (381, false), .single 10711 (383, false), .single 1554 (1149, false), .single 1558 (1151, false)], 17246⟩,
  ⟨[.single 10707 (379, false), .single 19895 (1147, true)], 1550⟩,
  ⟨[.single 12145 (2648, true), .single 13090 (2753, true), .single 12160 (2642, false), .single 13105 (2747, false)], 16636⟩,
  ⟨[.single 10683 (331, false), .single 10681 (329, false), .single 10685 (333, false), .single 10687 (335, false), .single 1063 (907, false), .single 1059 (905, false), .single 1067 (909, false), .single 1071 (911, false)], 17219⟩]

private theorem payload7_pass : checkShared table 19883 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 19883 19899 :=
  checkShared_advances payload7_pass

theorem advances : PivotRup.Advances original 19771 19899 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part006
