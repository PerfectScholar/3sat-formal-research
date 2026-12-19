import ResidualCoupledSharedPairs4096Table

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part002

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List SharedStep := [
  ⟨[.single 5257 (1653, true), .single 5241 (1651, true), .single 19254 (1648, true)], 5283⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11433 (2569, true), .single 11447 (2571, true), .single 11466 (2565, false), .single 12064 (2639, true), .single 12078 (2641, true), .single 12096 (2635, false), .single 10773 (2505, true), .shared 8, .single 18493 (3202, false), .single 18255 (3062, false), .single 13151 (2760, true), .single 10469 (2487, true), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 18402 (3146, false), .single 18144 (3006, false), .single 17809 (2831, false), .single 17889 (2880, false), .single 18934 (2656, false), .single 12883 (2730, true), .single 11624 (2590, true), .single 10561 (2492, true), .single 10441 (2485, true), .single 18968 (2684, false), .single 17988 (2936, false), .single 13123 (2757, true), .single 10537 (2491, true), .single 10417 (2484, true), .single 11612 (2589, true), .single 12871 (2729, true), .single 19073 (2768, false), .single 18297 (3104, false), .single 18674 (3328, false), .single 13165 (2754, false), .single 16446 (2488, false), .single 10497 (2481, false), .single 11651 (2586, false), .single 12911 (2726, false)], 16629⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11673 (2596, true), .single 11699 (2599, true), .single 11716 (2593, false), .single 12304 (2666, true), .single 12330 (2669, true), .single 12346 (2663, false), .single 10773 (2505, true), .shared 8, .single 13375 (2785, true), .single 13403 (2788, true), .single 13417 (2782, false), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 19036 (2740, false), .single 18968 (2684, false), .single 18649 (3314, false), .single 18566 (3258, false), .single 18195 (3048, false), .single 17988 (2936, false), .single 17909 (2887, false), .single 18386 (3139, false), .single 18116 (2999, false), .single 18344 (3118, false), .single 17781 (2824, false), .single 18893 (2628, false), .single 11360 (2561, true), .single 12808 (2722, true), .single 11353 (2560, true), .single 12802 (2721, true), .single 11395 (2558, false), .single 12844 (2719, false)], 16631⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11673 (2596, true), .single 11699 (2599, true), .single 11716 (2593, false), .single 12304 (2666, true), .single 12330 (2669, true), .single 12346 (2663, false), .single 10773 (2505, true), .shared 8, .single 13375 (2785, true), .single 13403 (2788, true), .single 13417 (2782, false), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 19036 (2740, false), .single 18968 (2684, false), .single 18649 (3314, false), .single 18566 (3258, false), .single 18195 (3048, false), .single 17988 (2936, false), .single 17909 (2887, false), .single 18386 (3139, false), .single 18116 (2999, false), .single 18344 (3118, false), .single 17781 (2824, false), .single 18893 (2628, false), .single 11360 (2561, true), .single 12808 (2722, true), .single 11356 (2560, true), .single 12804 (2721, true), .single 11395 (2558, false), .single 12844 (2719, false)], 16631⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11673 (2596, true), .single 11699 (2599, true), .single 11716 (2593, false), .single 12304 (2666, true), .single 12330 (2669, true), .single 12346 (2663, false), .single 10773 (2505, true), .shared 8, .single 13375 (2785, true), .single 13403 (2788, true), .single 13417 (2782, false), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 19036 (2740, false), .single 18968 (2684, false), .single 18649 (3314, false), .single 18566 (3258, false), .single 18195 (3048, false), .single 17988 (2936, false), .single 17909 (2887, false), .single 18386 (3139, false), .single 18116 (2999, false), .single 18344 (3118, false), .single 17781 (2824, false), .single 18893 (2628, false), .single 11360 (2561, true), .single 12808 (2722, true), .single 11357 (2560, true), .single 12806 (2721, true), .single 11395 (2558, false), .single 12844 (2719, false)], 16631⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11433 (2569, true), .single 11447 (2571, true), .single 11466 (2565, false), .single 11673 (2596, true), .single 11699 (2599, true), .single 11716 (2593, false), .single 12064 (2639, true), .single 12078 (2641, true), .single 12096 (2635, false), .single 12304 (2666, true), .single 12330 (2669, true), .single 12346 (2663, false), .single 10773 (2505, true), .shared 8, .single 18493 (3202, false), .single 18255 (3062, false), .single 10701 (2501, true), .single 12958 (2739, true), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 17809 (2831, false), .single 18968 (2684, false), .single 18566 (3258, false), .single 17988 (2936, false), .single 17909 (2887, false), .single 18344 (3118, false), .single 10649 (2498, true), .single 12928 (2735, true), .single 10639 (2497, true), .single 13373 (2784, true), .single 12973 (2733, false), .single 10724 (2495, false)], 19242⟩,
  ⟨[.single 10297 (249, false), .single 10291 (235, false), .single 10289 (233, false), .single 10293 (241, false), .single 10299 (251, false), .single 10285 (225, false), .single 10287 (227, false), .single 10295 (243, false), .single 896 (825, false), .single 868 (811, false), .single 864 (809, false), .single 880 (817, false), .single 900 (827, false), .single 884 (819, false)], 17207⟩,
  ⟨[.single 10701 (2501, true), .single 10649 (2498, true), .single 10643 (2497, true), .single 19263 (2495, true)], 10724⟩,
  ⟨[.single 10701 (2501, true), .single 10649 (2498, true), .single 10641 (2497, true), .single 19262 (2495, true)], 10724⟩,
  ⟨[.single 10701 (2501, true), .single 10649 (2498, true), .single 10635 (2497, true), .single 19261 (2495, true)], 10724⟩,
  ⟨[.single 19201 (1543, false), .single 18789 (1578, false), .single 17669 (2201, false), .single 17630 (2159, false), .single 17539 (2096, false), .single 17485 (2047, false), .single 17402 (1984, false), .single 17352 (1935, false), .single 17093 (2425, false), .single 17036 (2369, false), .single 16996 (2327, false), .single 16932 (2264, false), .single 4786 (1603, true), .single 4094 (1561, true), .single 4126 (1563, true), .single 4818 (1605, true), .single 4150 (1557, false), .single 4846 (1599, false)], 9790⟩,
  ⟨[.single 13115 (229, false), .single 856 (805, false), .single 13121 (239, false), .single 876 (815, false), .single 13119 (237, false), .single 872 (813, false), .single 13117 (231, false), .single 860 (807, false), .single 4770 (87, false), .single 4778 (95, false), .single 4776 (93, false), .single 891 (823, false), .single 907 (831, false), .single 903 (829, false)], 17207⟩,
  ⟨[.single 6768 (1820, true), .single 6264 (1764, true), .single 5508 (1680, true), .single 7209 (1869, true), .single 5524 (1682, true), .single 6280 (1766, true), .single 7225 (1871, true), .single 6784 (1822, true), .single 5538 (1676, false), .single 6294 (1760, false), .single 7239 (1865, false), .single 6798 (1816, false)], 19269⟩,
  ⟨[.single 19201 (1543, false), .single 17480 (2047, false), .single 17399 (1984, false), .single 17349 (1935, false), .single 17034 (2369, false), .single 16994 (2327, false), .single 18780 (1578, false), .single 17090 (2425, false), .single 17535 (2096, false), .single 17663 (2201, false), .single 7201 (1868, true), .single 7071 (1854, true), .single 6760 (1819, true), .single 6256 (1763, true), .single 6065 (1742, true), .single 5500 (1679, true), .single 5524 (1682, true), .single 6280 (1766, true), .single 7225 (1871, true), .single 6784 (1822, true), .single 5536 (1676, false), .single 6292 (1760, false), .single 7237 (1865, false), .single 6796 (1816, false)], 19145⟩,
  ⟨[.single 10851 (211, false), .single 1989 (1363, false), .single 10853 (213, false), .single 1993 (1365, false), .single 10855 (215, false), .single 1997 (1367, false), .single 10857 (217, false), .single 2001 (1369, false), .single 10859 (219, false), .single 2005 (1371, false), .single 10863 (223, false), .single 2013 (1375, false), .single 10861 (221, false), .single 2009 (1373, false), .single 10849 (209, false), .single 1985 (1361, false), .single 13113 (207, false), .single 1981 (1359, false), .single 13111 (205, false), .single 1977 (1357, false), .single 13109 (199, false), .single 1965 (1351, false), .single 13107 (197, false), .single 1961 (1349, false), .single 11342 (193, false), .single 11345 (203, false), .single 11343 (195, false), .single 1973 (1355, false)], 17274⟩,
  ⟨[.single 19201 (1543, false), .single 5524 (1682, true), .single 6280 (1766, true), .single 7225 (1871, true), .single 6784 (1822, true), .single 5539 (1676, false), .single 6295 (1760, false), .single 7240 (1865, false), .single 6799 (1816, false)], 9790⟩]

private theorem payload0_pass : checkShared table 19259 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 19259 19275 :=
  checkShared_advances payload0_pass

private def payload1 : List SharedStep := [
  ⟨[.single 4078 (87, false), .single 4068 (67, false), .single 4082 (95, false), .single 1086 (919, false), .single 17218 (927, true)], 1102⟩,
  ⟨[.single 4094 (119, false), .single 4098 (127, false), .single 1476 (1111, false), .single 1492 (1119, false)], 17242⟩,
  ⟨[.single 10305 (2477, true), .single 10297 (2476, true), .single 19267 (2474, true)], 16431⟩,
  ⟨[.single 10305 (2477, true), .single 10291 (2476, true), .single 19268 (2474, true)], 16431⟩,
  ⟨[.single 10305 (2477, true), .single 10299 (2476, true), .single 19266 (2474, true)], 16431⟩,
  ⟨[.single 19201 (1543, false), .single 18829 (1592, false), .single 18767 (1564, false), .single 17689 (2208, false), .single 17584 (2138, false), .single 17526 (2089, false), .single 17308 (1914, false), .single 17071 (2404, false), .single 17014 (2348, false), .single 16895 (2229, false), .single 17391 (1977, false), .single 18734 (1550, false), .single 17440 (2026, false), .single 5572 (1688, true), .single 6707 (1814, true), .single 5259 (1653, true), .single 5765 (1709, true), .single 5007 (1625, true), .single 6203 (1758, true), .single 7274 (1877, true), .single 6195 (1757, true), .single 7266 (1876, true), .single 4999 (1624, true), .single 6699 (1813, true), .single 5251 (1652, true), .single 5564 (1687, true), .single 5757 (1708, true), .single 6230 (1753, false), .single 7301 (1872, false), .single 5033 (1620, false), .single 6734 (1809, false), .single 5285 (1648, false), .single 5600 (1683, false), .single 5789 (1704, false)], 16402⟩,
  ⟨[.single 5306 (77, false), .single 5307 (79, false), .single 5311 (95, false), .single 871 (813, false), .single 875 (815, false), .single 907 (831, false)], 17207⟩,
  ⟨[.single 13151 (2760, true), .single 13121 (2756, true), .single 19264 (2754, true)], 13162⟩,
  ⟨[.single 10531 (247, false), .single 892 (823, false), .single 10527 (243, false), .single 884 (819, false), .single 10521 (229, false), .single 856 (805, false), .single 10525 (241, false), .single 880 (817, false), .single 10523 (231, false), .single 860 (807, false), .single 10519 (227, false), .single 10517 (225, false), .single 10405 (237, false), .single 10407 (239, false), .single 10415 (255, false), .single 10413 (253, false), .single 872 (813, false), .single 876 (815, false), .single 908 (831, false), .single 904 (829, false)], 17207⟩,
  ⟨[.single 2058 (1397, false), .single 1668 (1205, false), .single 1278 (1013, false), .single 1294 (1021, false), .single 1684 (1213, false), .single 2074 (1405, false), .single 17230 (1023, true), .single 17253 (1215, true), .single 17278 (1407, true), .single 1297 (127, true), .single 1687 (159, true), .single 2077 (191, true)], 3046⟩,
  ⟨[.shared 7, .single 11905 (2614, false), .single 11673 (2596, true), .single 11699 (2599, true), .single 11716 (2593, false), .single 12304 (2666, true), .single 12330 (2669, true), .single 12346 (2663, false), .single 10773 (2505, true), .shared 8, .single 13375 (2785, true), .single 13403 (2788, true), .single 13417 (2782, false), .single 10701 (2501, true), .single 11108 (2533, true), .single 11119 (2534, true), .single 11147 (2530, false), .single 10073 (2463, true), .single 10095 (2464, true), .single 16424 (2460, false), .single 19036 (2740, false), .single 18968 (2684, false), .single 18649 (3314, false), .single 18566 (3258, false), .single 18195 (3048, false), .single 17988 (2936, false), .single 17909 (2887, false), .single 18386 (3139, false), .single 18116 (2999, false), .single 18344 (3118, false), .single 17781 (2824, false), .single 18893 (2628, false), .single 11360 (2561, true), .single 10305 (2477, true), .single 10649 (2498, true), .single 12808 (2722, true), .single 10347 (2479, true), .single 10691 (2500, true), .single 11381 (2563, true), .single 12830 (2724, true), .single 16436 (2474, false), .single 10730 (2495, false), .single 11400 (2558, false), .single 12849 (2719, false)], 16631⟩,
  ⟨[.single 2046 (1391, false), .single 1656 (1199, false), .single 1266 (1007, false), .single 1262 (1005, false), .single 1652 (1197, false), .single 2042 (1389, false)], 19284⟩,
  ⟨[.single 10469 (2487, true), .single 10441 (2485, true), .single 10407 (2483, true), .single 19282 (2481, true)], 10494⟩,
  ⟨[.single 19201 (1543, false), .single 4092 (1561, true), .single 4782 (1603, true), .single 4150 (1557, false), .single 4846 (1599, false)], 16406⟩,
  ⟨[.single 19089 (325, false), .single 1831 (1285, false), .single 19084 (327, false), .single 1835 (1287, false), .single 19088 (323, false), .single 19085 (321, false), .single 10695 (351, false), .single 10693 (349, false), .single 10683 (331, false), .single 10681 (329, false), .single 10685 (333, false), .single 10687 (335, false), .single 10689 (345, false), .single 1883 (1311, false), .single 1879 (1309, false), .single 1843 (1291, false), .single 1839 (1289, false), .single 1847 (1293, false), .single 1851 (1295, false), .single 1871 (1305, false)], 17265⟩,
  ⟨[.single 4130 (191, false), .single 4116 (163, false), .single 4124 (179, false), .single 4126 (183, false), .single 2077 (1407, false), .single 2053 (1395, false), .single 2061 (1399, false)], 17279⟩]

private theorem payload1_pass : checkShared table 19275 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 19275 19291 :=
  checkShared_advances payload1_pass

private def payload2 : List SharedStep := [
  ⟨[.single 5241 (1651, true), .single 5270 (1654, true), .single 5284 (1648, false), .single 5493 (1679, true), .single 5522 (1682, true), .single 5536 (1676, false), .single 18815 (1592, false), .single 18751 (1564, false), .single 17576 (2138, false), .single 17501 (2082, false), .single 17301 (1914, false), .single 17369 (1970, false), .single 18784 (1578, false), .single 18720 (1550, false), .single 17433 (2026, false), .single 17648 (2194, false), .single 5745 (1707, true), .single 4989 (1623, true), .single 5007 (1625, true), .single 5765 (1709, true), .single 5031 (1620, false), .single 5787 (1704, false)], 19098⟩,
  ⟨[.single 19201 (1543, false), .single 17702 (2215, false), .single 17108 (2439, false), .single 17555 (2103, false), .single 17631 (2159, false), .single 4330 (1575, true), .single 4562 (1589, true), .single 4592 (1591, true), .single 4360 (1577, true), .single 4614 (1585, false), .single 4382 (1571, false)], 9796⟩,
  ⟨[.single 12570 (317, false), .single 1814 (1277, false), .single 12564 (305, false), .single 1790 (1265, false), .single 12568 (313, false), .single 1806 (1273, false), .single 5768 (143, false), .single 1785 (1263, false), .single 5767 (141, false), .single 1781 (1261, false), .single 5766 (139, false), .single 1777 (1259, false), .single 5765 (137, false), .single 1773 (1257, false), .single 5764 (135, false), .single 1769 (1255, false), .single 5763 (133, false), .single 1765 (1253, false), .single 5761 (129, false), .single 10213 (315, false), .single 10215 (319, false), .single 10211 (311, false), .single 10201 (291, false), .single 1810 (1275, false), .single 1818 (1279, false), .single 1802 (1271, false)], 17263⟩,
  ⟨[.single 19201 (1543, false), .single 17575 (2138, false), .single 17517 (2089, false), .single 17332 (1928, false), .single 17067 (2404, false), .single 16970 (2306, false), .single 16922 (2257, false), .single 17042 (2376, false), .single 17465 (2040, false), .single 17681 (2208, false), .single 18813 (1592, false), .single 7260 (1875, true), .single 6693 (1812, true), .single 6506 (1791, true), .single 6000 (1735, true), .single 6522 (1793, true), .single 7276 (1877, true), .single 6016 (1737, true), .single 5260 (1653, true), .single 6709 (1814, true), .single 6543 (1788, false), .single 7299 (1872, false), .single 6039 (1732, false), .single 5283 (1648, false), .single 6732 (1809, false)], 16403⟩,
  ⟨[.single 12570 (317, false), .single 2204 (1469, false), .single 12564 (305, false), .single 2180 (1457, false), .shared 9, .shared 10, .shared 11, .shared 12, .single 4362 (191, false), .single 4348 (165, false), .single 4350 (167, false), .single 4352 (173, false), .single 4354 (175, false), .single 4358 (183, false), .single 2207 (1471, false), .single 2155 (1445, false), .single 2159 (1447, false), .single 2171 (1453, false), .single 2175 (1455, false), .single 2191 (1463, false)], 17286⟩,
  ⟨[.single 5508 (119, false), .single 1541 (1143, false), .single 5507 (117, false), .single 1537 (1141, false), .single 5506 (115, false), .single 1533 (1139, false), .single 5505 (113, false), .single 1529 (1137, false), .single 5504 (103, false), .single 1509 (1127, false), .single 5503 (101, false), .single 1505 (1125, false), .shared 13, .single 6703 (121, false), .single 1545 (1145, false), .single 6701 (107, false), .single 1517 (1131, false), .single 6699 (105, false), .single 1513 (1129, false), .single 6705 (123, false), .single 1549 (1147, false), .single 10469 (365, false), .single 10479 (383, false), .single 10477 (381, false), .single 1522 (1133, false), .single 1558 (1151, false), .single 1554 (1149, false)], 17245⟩,
  ⟨[.single 5508 (119, false), .single 1476 (1111, false), .single 5507 (117, false), .single 1472 (1109, false), .single 5506 (115, false), .single 1468 (1107, false), .single 5505 (113, false), .single 1464 (1105, false), .single 5504 (103, false), .single 1444 (1095, false), .single 5503 (101, false), .single 1440 (1093, false), .shared 13, .single 6703 (121, false), .single 1480 (1113, false), .single 6701 (107, false), .single 1452 (1099, false), .single 6699 (105, false), .single 1448 (1097, false), .single 6705 (123, false), .single 1484 (1115, false), .single 10695 (351, false), .single 10693 (349, false), .single 10685 (333, false), .single 10687 (335, false), .single 1493 (1119, false), .single 1489 (1117, false), .single 1457 (1101, false), .single 1461 (1103, false)], 17241⟩,
  ⟨[.single 5508 (119, false), .single 1476 (1111, false), .single 5507 (117, false), .single 1472 (1109, false), .single 5506 (115, false), .single 1468 (1107, false), .single 5505 (113, false), .single 1464 (1105, false), .single 5504 (103, false), .single 1444 (1095, false), .single 5503 (101, false), .single 1440 (1093, false), .shared 13, .single 6703 (121, false), .single 1480 (1113, false), .single 6701 (107, false), .single 1452 (1099, false), .single 6699 (105, false), .single 1448 (1097, false), .single 6705 (123, false), .single 1484 (1115, false), .single 11444 (351, false), .single 11443 (349, false), .single 11439 (333, false), .single 11440 (335, false), .single 1493 (1119, false), .single 1489 (1117, false), .single 1457 (1101, false), .single 1461 (1103, false)], 17241⟩,
  ⟨[.single 5498 (83, false), .single 1143 (947, false), .single 5497 (81, false), .single 1139 (945, false), .single 5494 (67, false), .single 4314 (95, false), .single 1167 (959, false), .single 4312 (93, false), .single 1163 (957, false), .single 4306 (79, false), .single 1135 (943, false), .single 4304 (77, false), .single 1131 (941, false), .single 4300 (69, false), .single 1115 (933, false), .single 4308 (85, false), .single 1147 (949, false), .single 4310 (87, false), .single 1151 (951, false), .single 4302 (71, false), .single 1119 (935, false), .single 11702 (379, false), .single 11697 (361, false), .single 11698 (363, false), .single 11701 (377, false), .single 1160 (955, false), .single 1124 (937, false), .single 1128 (939, false), .single 1156 (953, false)], 17220⟩,
  ⟨[.single 5508 (119, false), .single 1346 (1047, false), .single 5507 (117, false), .single 1342 (1045, false), .single 5506 (115, false), .single 1338 (1043, false), .single 5505 (113, false), .single 1334 (1041, false), .single 5504 (103, false), .single 1314 (1031, false), .single 5503 (101, false), .single 1310 (1029, false), .shared 13, .single 6703 (121, false), .single 1350 (1049, false), .single 6701 (107, false), .single 1322 (1035, false), .single 6699 (105, false), .single 1318 (1033, false), .single 6705 (123, false), .single 1354 (1051, false), .single 10431 (287, false), .single 10423 (271, false), .single 10421 (269, false), .single 10429 (285, false), .single 1363 (1055, false), .single 1331 (1039, false), .single 1327 (1037, false), .single 1359 (1053, false)], 17233⟩,
  ⟨[.single 10471 (367, false), .single 19296 (1135, true)], 1526⟩,
  ⟨[.single 19201 (1543, false)], 16406⟩,
  ⟨[.single 19201 (1543, false)], 9794⟩,
  ⟨[.single 19201 (1543, false)], 19104⟩,
  ⟨[.single 19201 (1543, false)], 9790⟩,
  ⟨[.single 19201 (1543, false)], 16407⟩]

private theorem payload2_pass : checkShared table 19291 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 19291 19307 :=
  checkShared_advances payload2_pass

private def payload3 : List SharedStep := [
  ⟨[.single 19201 (1543, false)], 16405⟩,
  ⟨[.single 19201 (1543, false)], 19100⟩,
  ⟨[.single 19201 (1543, false)], 19108⟩,
  ⟨[.single 19201 (1543, false)], 19101⟩,
  ⟨[.single 19201 (1543, false)], 19138⟩,
  ⟨[.single 19201 (1543, false)], 16599⟩,
  ⟨[.single 19201 (1543, false)], 9798⟩,
  ⟨[.single 19201 (1543, false)], 19115⟩,
  ⟨[.single 19201 (1543, false)], 9796⟩,
  ⟨[.single 19201 (1543, false)], 19126⟩,
  ⟨[.single 19201 (1543, false)], 19143⟩,
  ⟨[.single 19201 (1543, false)], 19127⟩,
  ⟨[.single 19201 (1543, false)], 16404⟩,
  ⟨[.single 19201 (1543, false)], 19139⟩,
  ⟨[.single 19201 (1543, false)], 16399⟩,
  ⟨[.single 19201 (1543, false)], 19128⟩]

private theorem payload3_pass : checkShared table 19307 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 19307 19323 :=
  checkShared_advances payload3_pass

private def payload4 : List SharedStep := [
  ⟨[.single 19201 (1543, false)], 19132⟩,
  ⟨[.single 19201 (1543, false)], 16400⟩,
  ⟨[.single 19201 (1543, false)], 19116⟩,
  ⟨[.single 19201 (1543, false)], 16401⟩,
  ⟨[.single 19201 (1543, false)], 9782⟩,
  ⟨[.single 19201 (1543, false)], 19117⟩,
  ⟨[.single 19201 (1543, false)], 19105⟩,
  ⟨[.single 19201 (1543, false)], 19118⟩,
  ⟨[.single 19201 (1543, false)], 16408⟩,
  ⟨[.single 19201 (1543, false)], 16402⟩,
  ⟨[.single 19201 (1543, false)], 16403⟩,
  ⟨[.single 19201 (1543, false)], 16647⟩,
  ⟨[.single 19201 (1543, false)], 19123⟩,
  ⟨[.single 19201 (1543, false)], 19102⟩,
  ⟨[.single 19201 (1543, false)], 19144⟩,
  ⟨[.single 19201 (1543, false)], 16738⟩]

private theorem payload4_pass : checkShared table 19323 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 19323 19339 :=
  checkShared_advances payload4_pass

private def payload5 : List SharedStep := [
  ⟨[.single 19201 (1543, false)], 19164⟩,
  ⟨[.single 19199 (1548, true), .single 19192 (1546, true)], 19133⟩,
  ⟨[.single 19201 (1543, false)], 19161⟩,
  ⟨[.single 19201 (1543, false)], 19158⟩,
  ⟨[.single 19201 (1543, false)], 19111⟩,
  ⟨[.single 19201 (1543, false)], 16790⟩,
  ⟨[.single 19201 (1543, false)], 19131⟩,
  ⟨[.single 19201 (1543, false)], 16736⟩,
  ⟨[.single 19201 (1543, false)], 19140⟩,
  ⟨[.single 19201 (1543, false)], 19159⟩,
  ⟨[.single 19201 (1543, false)], 19160⟩,
  ⟨[.single 19201 (1543, false)], 16812⟩,
  ⟨[.single 19201 (1543, false)], 19150⟩,
  ⟨[.single 19201 (1543, false)], 19130⟩,
  ⟨[.single 19201 (1543, false)], 19148⟩,
  ⟨[.single 19201 (1543, false)], 19154⟩]

private theorem payload5_pass : checkShared table 19339 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 19339 19355 :=
  checkShared_advances payload5_pass

private def payload6 : List SharedStep := [
  ⟨[.single 19201 (1543, false)], 19155⟩,
  ⟨[.single 19201 (1543, false)], 19153⟩,
  ⟨[.single 19201 (1543, false)], 19147⟩,
  ⟨[.single 19201 (1543, false)], 19146⟩,
  ⟨[.single 19201 (1543, false)], 16727⟩,
  ⟨[.single 19201 (1543, false)], 16741⟩,
  ⟨[.single 19201 (1543, false)], 16742⟩,
  ⟨[.single 19201 (1543, false)], 16798⟩,
  ⟨[.single 19201 (1543, false)], 19109⟩,
  ⟨[.single 19201 (1543, false)], 19156⟩,
  ⟨[.single 19201 (1543, false)], 19163⟩,
  ⟨[.single 19201 (1543, false)], 16764⟩,
  ⟨[.single 19201 (1543, false)], 19166⟩,
  ⟨[.single 19201 (1543, false)], 19167⟩,
  ⟨[.single 19201 (1543, false)], 19174⟩,
  ⟨[.single 19201 (1543, false)], 19179⟩]

private theorem payload6_pass : checkShared table 19355 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 19355 19371 :=
  checkShared_advances payload6_pass

private def payload7 : List SharedStep := [
  ⟨[.single 19201 (1543, false)], 19180⟩,
  ⟨[.single 19201 (1543, false)], 19181⟩,
  ⟨[.single 19201 (1543, false)], 19182⟩,
  ⟨[.single 19192 (1546, true)], 19191⟩,
  ⟨[.single 19201 (1543, false)], 19193⟩,
  ⟨[.single 5508 (119, false), .single 1216 (983, false), .single 5507 (117, false), .single 1212 (981, false), .single 5506 (115, false), .single 1208 (979, false), .single 5505 (113, false), .single 1204 (977, false), .single 5504 (103, false), .single 1184 (967, false), .single 5503 (101, false), .single 1180 (965, false), .shared 13, .single 6703 (121, false), .single 1220 (985, false), .single 6701 (107, false), .single 1192 (971, false), .single 6699 (105, false), .single 1188 (969, false), .single 6705 (123, false), .single 1224 (987, false), .single 12918 (205, false), .single 12920 (207, false), .single 12922 (221, false), .single 12924 (223, false), .single 1197 (973, false), .single 1201 (975, false), .single 1229 (989, false), .single 1233 (991, false)], 17225⟩,
  ⟨[.single 4314 (95, false), .single 972 (863, false), .single 4312 (93, false), .single 968 (861, false), .single 4306 (79, false), .single 940 (847, false), .single 4304 (77, false), .single 936 (845, false), .single 4300 (69, false), .single 920 (837, false), .single 4308 (85, false), .single 952 (853, false), .single 4310 (87, false), .single 956 (855, false), .single 4302 (71, false), .single 924 (839, false), .single 10649 (265, false), .single 10651 (267, false), .single 10657 (281, false), .single 10659 (283, false), .single 929 (841, false), .single 933 (843, false), .single 961 (857, false), .single 965 (859, false)], 17208⟩,
  ⟨[.single 19040 (2740, false), .single 18651 (3314, false), .single 18615 (3286, false), .single 18510 (3216, false), .single 18440 (3167, false), .single 18348 (3118, false), .single 18198 (3048, false), .single 18120 (2999, false), .single 18041 (2950, false), .single 17961 (2901, false), .single 17833 (2838, false), .single 12818 (2723, true), .single 12125 (2646, true), .single 10205 (2471, true), .single 10173 (2469, true), .single 10759 (2504, true), .single 11859 (2616, true), .single 12109 (2644, true), .single 12422 (2679, true), .single 12615 (2700, true), .single 12802 (2721, true), .single 13369 (2784, true), .single 10262 (2467, false), .single 12152 (2642, false), .single 12845 (2719, false)], 19185⟩,
  ⟨[.single 4314 (95, false), .single 907 (831, false), .single 4312 (93, false), .single 903 (829, false), .single 4306 (79, false), .single 875 (815, false), .single 4304 (77, false), .single 871 (813, false), .single 4300 (69, false), .single 855 (805, false), .single 4308 (85, false), .single 887 (821, false), .single 4310 (87, false), .single 891 (823, false), .single 4302 (71, false), .single 859 (807, false), .single 13056 (249, false), .single 13058 (251, false), .single 896 (825, false), .single 900 (827, false)], 17204⟩,
  ⟨[.single 4346 (159, false), .single 1752 (1247, false), .single 4344 (157, false), .single 1748 (1245, false), .single 4340 (149, false), .single 1732 (1237, false), .single 4338 (143, false), .single 1720 (1231, false), .single 4336 (141, false), .single 1716 (1229, false), .single 4342 (151, false), .single 1736 (1239, false), .single 4332 (133, false), .single 1700 (1221, false), .single 4334 (135, false), .single 1704 (1223, false), .single 6713 (155, false), .single 1744 (1243, false), .single 6707 (137, false), .single 1708 (1225, false), .single 6711 (153, false), .single 1740 (1241, false), .single 10535 (259, false), .single 10541 (273, false), .single 17257 (1233, true)], 1725⟩,
  ⟨[.single 18096 (2992, false), .single 19012 (2712, false), .single 17788 (2824, false), .single 18903 (2628, false), .single 17891 (2880, false), .single 18936 (2656, false), .single 10865 (2511, true), .single 12548 (2693, true), .single 18470 (3195, false), .single 18551 (3251, false), .single 10956 (2509, false), .single 12595 (2691, false)], 16635⟩,
  ⟨[.single 4360 (189, false), .single 2008 (1373, false), .single 4358 (183, false), .single 1996 (1367, false), .single 4356 (181, false), .single 1992 (1365, false), .single 4354 (175, false), .single 1980 (1359, false), .single 4352 (173, false), .single 1976 (1357, false), .single 4350 (167, false), .single 1964 (1351, false), .single 4348 (165, false), .single 1960 (1349, false), .single 4362 (191, false), .single 2012 (1375, false), .single 6721 (187, false), .single 2004 (1371, false), .single 6717 (171, false), .single 1972 (1355, false), .single 6715 (169, false), .single 1968 (1353, false), .single 6719 (185, false), .single 2000 (1369, false), .single 11342 (193, false), .single 11346 (209, false), .single 11343 (195, false), .single 11347 (211, false), .single 1985 (1361, false), .single 17274 (1363, true)], 1989⟩,
  ⟨[.shared 14, .shared 15, .shared 16, .shared 17, .shared 18, .shared 19, .shared 20, .shared 21, .shared 22, .shared 23, .shared 24, .shared 25, .single 11606 (241, false), .single 11602 (225, false), .single 11603 (227, false), .single 11607 (243, false), .single 2050 (1393, false), .single 17278 (1395, true)], 2054⟩,
  ⟨[.single 4360 (189, false), .single 2008 (1373, false), .single 4358 (183, false), .single 1996 (1367, false), .single 4356 (181, false), .single 1992 (1365, false), .single 4354 (175, false), .single 1980 (1359, false), .single 4352 (173, false), .single 1976 (1357, false), .single 4350 (167, false), .single 1964 (1351, false), .single 4348 (165, false), .single 1960 (1349, false), .single 4362 (191, false), .single 2012 (1375, false), .single 6721 (187, false), .single 2004 (1371, false), .single 6717 (171, false), .single 1972 (1355, false), .single 6715 (169, false), .single 1968 (1353, false), .single 6719 (185, false), .single 2000 (1369, false), .single 11846 (193, false), .single 11847 (195, false)], 17274⟩,
  ⟨[.single 13314 (2778, true), .single 12371 (2673, true), .single 13062 (2750, true), .single 11926 (2624, true), .single 12682 (2708, true), .single 13348 (2775, false), .single 12403 (2670, false), .single 13096 (2747, false), .single 11962 (2621, false), .single 12718 (2705, false)], 16636⟩,
  ⟨[.shared 14, .shared 15, .shared 16, .shared 17, .shared 18, .shared 19, .shared 20, .shared 21, .shared 22, .shared 23, .shared 24, .shared 25, .single 10061 (241, false), .single 10053 (225, false), .single 2050 (1393, false)], 17278⟩]

private theorem payload7_pass : checkShared table 19371 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 19371 19387 :=
  checkShared_advances payload7_pass

theorem advances : PivotRup.Advances original 19259 19387 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part002
