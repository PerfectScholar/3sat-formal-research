import ResidualCoupledSharedPairs4096Table

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part007

open TrieRup
set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def payload0 : List SharedStep := [
  ⟨[.single 12887 (325, false), .single 12889 (327, false), .single 1051 (901, false), .single 1055 (903, false)], 19898⟩,
  ⟨[.single 17898 (2880, false), .single 18950 (2656, false), .shared 218, .shared 219, .shared 220, .single 19024 (2712, false), .single 18102 (2992, false)], 19831⟩,
  ⟨[.single 1067 (909, false), .single 1847 (1293, false), .single 17219 (901, true), .single 17265 (1285, true), .single 1050 (69, true), .single 1830 (133, true)], 19310⟩,
  ⟨[.single 10691 (347, false), .single 1485 (1115, false), .single 10695 (351, false), .single 1493 (1119, false), .single 11633 (343, false), .single 11628 (325, false), .single 11630 (337, false), .single 11631 (339, false), .single 11632 (341, false), .single 1477 (1111, false), .single 1441 (1093, false), .single 1465 (1105, false), .single 1469 (1107, false), .single 1473 (1109, false)], 17242⟩,
  ⟨[.shared 218, .single 18390 (3139, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 17992 (2936, false), .single 17914 (2887, false), .single 17786 (2824, false), .single 18901 (2628, false), .single 12816 (2723, true), .single 12312 (2667, true), .single 10321 (2478, true), .single 10353 (2480, true), .single 19828 (2474, true)], 16439⟩,
  ⟨[.single 1059 (905, false), .single 1839 (1289, false)], 19901⟩,
  ⟨[.single 13383 (2786, true), .single 11368 (2562, true), .single 10321 (2478, true), .single 13391 (2787, true), .single 10337 (2479, true), .single 11376 (2563, true), .single 13418 (2782, false), .single 16438 (2474, false), .single 11402 (2558, false)], 19866⟩,
  ⟨[.single 18436 (3167, false), .single 17826 (2838, false), .single 18660 (3321, false), .single 18622 (3293, false), .single 17956 (2901, false), .single 18058 (2957, false), .single 18216 (3055, false), .single 18517 (3223, false), .single 12678 (2707, true), .single 12145 (2648, true), .single 12710 (2711, true), .single 13090 (2753, true), .single 12721 (2705, false)], 19887⟩,
  ⟨[.single 19041 (2740, false), .single 18652 (3314, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 13383 (2786, true), .single 12133 (2647, true), .single 13393 (2787, true), .single 18617 (3286, false), .single 18513 (3216, false), .single 12153 (2642, false), .single 13418 (2782, false)], 16632⟩,
  ⟨[.single 11638 (369, false), .single 1530 (1137, false), .single 11640 (373, false), .single 19874 (1141, true)], 1538⟩,
  ⟨[.shared 22, .shared 23, .shared 24, .shared 25, .single 11605 (231, false), .single 11608 (245, false), .single 11606 (241, false), .single 11609 (247, false), .single 11604 (229, false), .single 11607 (243, false), .single 2030 (1383, false), .single 2058 (1397, false), .single 2050 (1393, false), .single 2062 (1399, false), .single 2026 (1381, false), .single 2054 (1395, false)], 17278⟩,
  ⟨[.shared 218, .single 18652 (3314, false), .single 18570 (3258, false), .single 18390 (3139, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 17992 (2936, false), .single 17914 (2887, false), .shared 220, .single 13383 (2786, true), .single 12816 (2723, true), .single 12312 (2667, true), .single 13391 (2787, true), .single 12320 (2668, true), .single 12824 (2724, true), .single 13418 (2782, false), .single 12347 (2663, false), .single 12851 (2719, false)], 16631⟩,
  ⟨[.single 12889 (2731, true), .single 12194 (2654, true), .single 12916 (2726, false), .single 12223 (2649, false)], 16630⟩,
  ⟨[.single 12816 (2723, true), .single 12826 (2724, true), .single 17966 (2901, false), .single 18443 (3167, false), .single 12851 (2719, false)], 19907⟩,
  ⟨[.single 10529 (245, false), .single 19878 (1013, true)], 1278⟩,
  ⟨[.single 10321 (2478, true), .single 10337 (2479, true), .single 19910 (2474, true)], 16438⟩]

private theorem payload0_pass : checkShared table 19899 payload0 = true := by
  decide +kernel

private theorem payload0_advance : PivotRup.Advances original 19899 19915 :=
  checkShared_advances payload0_pass

private def payload1 : List SharedStep := [
  ⟨[.single 10415 (255, false), .single 19876 (1023, true)], 1298⟩,
  ⟨[.shared 218, .shared 219, .shared 220, .single 10567 (2493, true), .single 11627 (2591, true), .single 19088 (2768, false), .single 18307 (3104, false), .single 16451 (2488, false), .single 11656 (2586, false)], 16627⟩,
  ⟨[.single 12889 (2731, true), .single 12385 (2675, true), .single 11186 (2542, true), .single 12194 (2654, true), .single 12916 (2726, false), .single 12412 (2670, false), .single 11215 (2537, false), .single 12223 (2649, false)], 16630⟩,
  ⟨[.single 18595 (3272, false), .single 18681 (3328, false), .single 18045 (2950, false), .single 18536 (3230, false), .single 17942 (2894, false), .single 18456 (3174, false), .single 18148 (3006, false), .single 17862 (2845, false), .single 12393 (2676, true), .single 12202 (2655, true), .single 12897 (2732, true)], 19917⟩,
  ⟨[.single 10919 (343, false), .single 10913 (337, false), .single 10915 (339, false), .single 10917 (341, false), .single 10923 (347, false), .single 10925 (349, false), .single 10927 (351, false), .single 1477 (1111, false), .single 1465 (1105, false), .single 1469 (1107, false), .single 1473 (1109, false), .single 1485 (1115, false), .single 1489 (1117, false), .single 1493 (1119, false)], 17242⟩,
  ⟨[.single 11368 (2562, true), .single 11384 (2564, true), .single 19903 (2558, true)], 11403⟩,
  ⟨[.single 10939 (379, false), .single 10933 (373, false), .single 10935 (375, false), .single 10941 (381, false), .single 10943 (383, false), .single 1550 (1147, false), .single 1538 (1141, false), .single 1542 (1143, false), .single 1554 (1149, false), .single 1558 (1151, false)], 17246⟩,
  ⟨[.single 1051 (901, false), .single 1831 (1285, false), .single 17217 (65, true), .single 17267 (129, true), .single 5005 (1625, true)], 19259⟩,
  ⟨[.single 11856 (229, false), .single 856 (805, false), .single 11861 (239, false), .single 876 (815, false), .single 11860 (237, false), .single 872 (813, false), .single 11858 (233, false), .single 864 (809, false), .single 11859 (235, false), .single 868 (811, false), .single 11857 (231, false), .single 860 (807, false), .single 11854 (225, false), .single 4770 (87, false), .single 4768 (85, false), .single 4772 (89, false), .single 4774 (91, false), .single 4778 (95, false), .single 891 (823, false), .single 887 (821, false), .single 895 (825, false), .single 899 (827, false), .single 907 (831, false)], 19856⟩,
  ⟨[.single 11935 (2625, true), .single 11951 (2627, true), .single 19216 (2621, true)], 11970⟩,
  ⟨[.single 4804 (153, false), .single 4798 (147, false), .single 4806 (155, false), .single 4810 (159, false), .single 1675 (1209, false), .single 1663 (1203, false), .single 1679 (1211, false), .single 1687 (1215, false)], 19855⟩,
  ⟨[.single 11954 (379, false), .single 11952 (375, false), .single 1550 (1147, false), .single 1542 (1143, false)], 17246⟩,
  ⟨[.single 12700 (343, false), .single 12704 (351, false), .single 12702 (347, false), .single 12698 (339, false), .single 1477 (1111, false), .single 1493 (1119, false), .single 1485 (1115, false), .single 1469 (1107, false)], 17242⟩,
  ⟨[.single 12710 (379, false), .single 12712 (383, false), .single 12708 (375, false), .single 1550 (1147, false), .single 1558 (1151, false), .single 1542 (1143, false)], 17246⟩,
  ⟨[.single 17889 (2880, false), .single 18934 (2656, false), .single 10409 (2483, true), .single 19767 (2481, true)], 10494⟩,
  ⟨[.single 10243 (375, false), .single 19889 (1143, true)], 1542⟩]

private theorem payload1_pass : checkShared table 19915 payload1 = true := by
  decide +kernel

private theorem payload1_advance : PivotRup.Advances original 19915 19931 :=
  checkShared_advances payload1_pass

private def payload2 : List SharedStep := [
  ⟨[.single 17889 (2880, false), .single 18934 (2656, false), .single 11624 (2590, true), .single 10561 (2492, true), .shared 218, .shared 219, .shared 220, .single 11874 (2618, true), .single 11368 (2562, true), .single 10321 (2478, true), .single 10789 (2506, true), .single 10797 (2507, true), .single 10565 (2493, true), .single 11626 (2591, true), .single 10333 (2479, true), .single 11374 (2563, true), .single 11878 (2619, true), .single 19019 (2712, false), .single 18099 (2992, false), .single 18305 (3104, false), .single 19085 (2768, false), .single 16460 (2502, false), .single 16449 (2488, false), .single 11654 (2586, false), .single 16438 (2474, false), .single 11402 (2558, false), .single 11906 (2614, false)], 16627⟩,
  ⟨[.single 10641 (2497, true), .single 11104 (2532, true), .single 10726 (2495, false), .single 11144 (2530, false)], 19823⟩,
  ⟨[.single 11874 (2618, true), .single 11854 (2616, true), .single 19853 (2614, true)], 11900⟩,
  ⟨[.single 6959 (1842, true), .single 16950 (2285, false), .single 6986 (1837, false)], 19307⟩,
  ⟨[.single 10321 (2478, true), .single 10287 (2476, true), .single 16432 (2474, false), .single 11874 (2618, true), .single 11855 (2616, true), .single 11900 (2614, false), .single 10789 (2506, true), .single 10751 (2504, true), .single 16454 (2502, false), .single 10561 (2492, true), .single 11624 (2590, true), .single 18934 (2656, false), .single 17889 (2880, false)], 19854⟩,
  ⟨[.single 10321 (2478, true), .single 10287 (2476, true), .single 16432 (2474, false), .single 11368 (2562, true), .single 11351 (2560, true), .single 11396 (2558, false), .single 11874 (2618, true), .single 11855 (2616, true), .single 11900 (2614, false), .single 10789 (2506, true), .single 10751 (2504, true), .single 16454 (2502, false), .single 18295 (3104, false), .single 19064 (2768, false), .single 18089 (2992, false), .single 18999 (2712, false), .single 10519 (2490, true), .single 19041 (2740, false), .single 18971 (2684, false), .single 18199 (3048, false), .single 17992 (2936, false), .single 17786 (2824, false), .single 18901 (2628, false), .single 10577 (2493, true), .single 18943 (2656, false), .single 17894 (2880, false), .single 16444 (2488, false)], 16627⟩,
  ⟨[.single 10321 (2478, true), .single 10287 (2476, true), .single 16432 (2474, false), .single 11368 (2562, true), .single 11351 (2560, true), .single 11396 (2558, false), .single 11874 (2618, true), .single 11855 (2616, true), .single 11900 (2614, false), .single 10789 (2506, true), .single 10751 (2504, true), .single 16454 (2502, false), .single 18420 (3160, false), .single 18588 (3272, false), .single 18507 (3216, false), .single 18295 (3104, false), .single 17827 (2838, false), .single 19064 (2768, false), .single 18035 (2950, false), .single 17931 (2894, false), .single 18089 (2992, false), .single 18999 (2712, false), .single 11603 (2588, true), .single 12107 (2644, true), .single 12359 (2672, true), .single 10519 (2490, true), .single 19041 (2740, false), .single 18199 (3048, false), .single 12135 (2647, true), .single 10575 (2493, true), .single 12387 (2675, true), .single 11631 (2591, true), .single 12153 (2642, false), .single 16444 (2488, false), .single 12405 (2670, false), .single 11649 (2586, false)], 16628⟩,
  ⟨[.single 10321 (2478, true), .single 10287 (2476, true), .single 16432 (2474, false), .single 11368 (2562, true), .single 11351 (2560, true), .single 11396 (2558, false), .single 11874 (2618, true), .single 11855 (2616, true), .single 11900 (2614, false), .single 10789 (2506, true), .single 10751 (2504, true), .single 16454 (2502, false), .single 18295 (3104, false), .single 19064 (2768, false), .single 18089 (2992, false), .single 18999 (2712, false), .single 11603 (2588, true), .single 10519 (2490, true), .shared 218, .shared 219, .shared 220, .single 10589 (2494, true), .single 11134 (2536, true), .single 11638 (2592, true), .single 17899 (2880, false), .single 18952 (2656, false), .single 16445 (2488, false), .single 11151 (2530, false), .single 11650 (2586, false)], 16627⟩,
  ⟨[.single 5502 (1680, true), .single 17506 (2082, false), .single 5537 (1676, false)], 19098⟩,
  ⟨[.single 11603 (2588, true), .single 11632 (2591, true), .single 19936 (2586, true)], 11649⟩,
  ⟨[.single 12954 (2738, true), .single 10925 (2514, true), .single 10693 (2500, true), .single 11695 (2598, true), .single 12977 (2733, false), .single 10957 (2509, false), .single 10731 (2495, false), .single 11717 (2593, false)], 19709⟩,
  ⟨[.single 10633 (2497, true), .single 19246 (2495, true)], 10725⟩,
  ⟨[.single 10321 (2478, true), .single 10349 (2480, true), .single 16439 (2474, false), .single 11368 (2562, true), .single 11382 (2564, true), .single 11403 (2558, false), .single 10089 (2464, true), .single 10117 (2466, true), .single 16428 (2460, false), .single 18309 (3104, false), .single 19091 (2768, false), .single 18103 (2992, false), .single 19026 (2712, false), .single 17897 (2880, false), .single 18948 (2656, false), .single 11634 (2592, true), .single 10581 (2494, true), .single 19041 (2740, false), .single 18971 (2684, false), .single 18199 (3048, false), .single 17992 (2936, false), .single 17786 (2824, false), .single 18901 (2628, false), .single 11874 (2618, true), .single 10789 (2506, true), .single 10519 (2490, true), .single 11603 (2588, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19454⟩,
  ⟨[.single 10321 (2478, true), .single 10349 (2480, true), .single 16439 (2474, false), .single 11368 (2562, true), .single 11382 (2564, true), .single 11403 (2558, false), .single 10089 (2464, true), .single 10117 (2466, true), .single 16428 (2460, false), .single 18309 (3104, false), .single 19091 (2768, false), .single 18103 (2992, false), .single 19026 (2712, false), .single 17897 (2880, false), .single 18948 (2656, false), .single 11634 (2592, true), .single 10581 (2494, true), .single 19041 (2740, false), .single 18971 (2684, false), .single 18199 (3048, false), .single 17992 (2936, false), .single 17786 (2824, false), .single 18901 (2628, false), .single 11874 (2618, true), .single 10789 (2506, true), .single 10521 (2490, true), .single 11604 (2588, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19454⟩,
  ⟨[.single 10321 (2478, true), .single 10349 (2480, true), .single 16439 (2474, false), .single 11368 (2562, true), .single 11382 (2564, true), .single 11403 (2558, false), .single 10089 (2464, true), .single 10117 (2466, true), .single 16428 (2460, false), .single 18309 (3104, false), .single 19091 (2768, false), .single 18103 (2992, false), .single 19026 (2712, false), .single 17897 (2880, false), .single 18948 (2656, false), .single 11634 (2592, true), .single 10581 (2494, true), .single 19041 (2740, false), .single 18971 (2684, false), .single 18199 (3048, false), .single 17992 (2936, false), .single 17786 (2824, false), .single 18901 (2628, false), .single 11874 (2618, true), .single 10789 (2506, true), .single 10523 (2490, true), .single 11605 (2588, true), .single 16445 (2488, false), .single 11650 (2586, false)], 19454⟩,
  ⟨[.single 12135 (2647, true), .single 13078 (2752, true), .single 12387 (2675, true), .single 10915 (2514, true), .single 12698 (2710, true), .single 12160 (2642, false), .single 13105 (2747, false), .single 12412 (2670, false), .single 10963 (2509, false), .single 12727 (2705, false)], 16636⟩]

private theorem payload2_pass : checkShared table 19931 payload2 = true := by
  decide +kernel

private theorem payload2_advance : PivotRup.Advances original 19931 19947 :=
  checkShared_advances payload2_pass

private def payload3 : List SharedStep := [
  ⟨[.single 12389 (343, false), .single 12383 (323, false), .single 12385 (327, false), .single 1477 (1111, false), .single 1445 (1095, false)], 17242⟩,
  ⟨[.single 10219 (327, false), .single 10223 (335, false), .single 1445 (1095, false), .single 1461 (1103, false)], 19863⟩,
  ⟨[.single 11189 (2542, true), .single 19946 (2537, true)], 11215⟩,
  ⟨[.single 10703 (2501, true), .single 10471 (2487, true), .single 12204 (2655, true), .single 12456 (2683, true), .single 12649 (2704, true), .single 10731 (2495, false), .single 10499 (2481, false), .single 12223 (2649, false), .single 12475 (2677, false), .single 12664 (2698, false)], 16634⟩,
  ⟨[.single 5501 (1680, true), .single 17505 (2082, false), .single 5537 (1676, false)], 19098⟩,
  ⟨[.single 10709 (381, false), .single 10711 (383, false), .single 1164 (957, false), .single 1168 (959, false)], 17223⟩,
  ⟨[.single 10917 (2514, true), .single 13202 (2766, true), .single 10457 (2486, true), .single 10963 (2509, false), .single 19713 (2481, true)], 10499⟩,
  ⟨[.single 10821 (2508, true), .single 11890 (2620, true), .single 16461 (2502, false), .single 11907 (2614, false)], 19920⟩,
  ⟨[.single 12639 (2703, true), .single 10221 (2472, true), .single 11187 (2542, true), .single 12664 (2698, false), .single 10263 (2467, false), .single 11215 (2537, false)], 19864⟩,
  ⟨[.single 12363 (2672, true), .single 13054 (2749, true), .single 12111 (2644, true), .single 10177 (2469, true), .single 12406 (2670, false), .single 13099 (2747, false), .single 12154 (2642, false), .single 10263 (2467, false)], 16636⟩,
  ⟨[.single 10869 (245, false), .single 10865 (241, false), .single 10871 (247, false), .single 10867 (243, false), .single 1668 (1205, false), .single 1660 (1201, false), .single 1672 (1207, false), .single 1664 (1203, false)], 17253⟩,
  ⟨[.single 12674 (2707, true), .single 19956 (2705, true)], 12721⟩,
  ⟨[.single 19041 (2740, false), .single 18199 (3048, false), .single 12359 (2672, true), .single 12611 (2700, true), .single 12107 (2644, true), .single 11161 (2539, true), .single 18999 (2712, false), .single 18089 (2992, false), .single 19064 (2768, false), .single 18295 (3104, false), .single 18588 (3272, false), .single 18420 (3160, false), .single 12406 (2670, false), .single 12658 (2698, false), .single 12154 (2642, false), .single 11209 (2537, false)], 16628⟩,
  ⟨[.single 11122 (2535, true), .single 19931 (2530, true)], 11150⟩,
  ⟨[.single 4800 (149, false), .single 19778 (1269, true)], 1797⟩,
  ⟨[.single 10755 (231, false), .single 10759 (235, false), .single 10757 (233, false), .single 10753 (229, false), .single 1250 (999, false), .single 1258 (1003, false), .single 1254 (1001, false), .single 1246 (997, false)], 17230⟩]

private theorem payload3_pass : checkShared table 19947 payload3 = true := by
  decide +kernel

private theorem payload3_advance : PivotRup.Advances original 19947 19963 :=
  checkShared_advances payload3_pass

private def payload4 : List SharedStep := [
  ⟨[.single 11881 (327, false), .single 11883 (331, false), .single 11882 (329, false), .single 11880 (325, false), .single 11879 (323, false), .single 1445 (1095, false), .single 1453 (1099, false), .single 1449 (1097, false), .single 1441 (1093, false)], 17242⟩,
  ⟨[.single 11347 (211, false), .single 1209 (979, false), .single 11344 (201, false), .single 1189 (969, false), .single 11345 (203, false), .single 1193 (971, false), .single 11349 (219, false), .single 1225 (987, false), .single 11346 (209, false), .single 1205 (977, false), .single 11343 (195, false), .single 11342 (193, false), .single 7014 (101, false), .single 7016 (103, false), .single 7020 (111, false), .single 1180 (965, false), .single 1184 (967, false), .single 1200 (975, false)], 17226⟩,
  ⟨[.single 5504 (1680, true), .single 6764 (1820, true), .single 17650 (2194, false), .single 17084 (2418, false), .single 5534 (1676, false), .single 6794 (1816, false)], 19324⟩,
  ⟨[.single 10095 (2464, true), .single 10053 (2462, true), .single 19933 (2460, true)], 16421⟩,
  ⟨[.single 5768 (143, false), .single 1655 (1199, false), .single 5767 (141, false), .single 1651 (1197, false), .single 5766 (139, false), .single 1647 (1195, false), .single 5764 (135, false), .single 1639 (1191, false), .single 5763 (133, false), .single 1635 (1189, false), .single 5761 (129, false), .single 10297 (249, false), .single 10293 (241, false), .single 10299 (251, false), .single 10295 (243, false), .single 1676 (1209, false), .single 1660 (1201, false), .single 1680 (1211, false), .single 1664 (1203, false)], 17255⟩,
  ⟨[.single 10291 (235, false), .single 10289 (233, false), .single 10293 (241, false), .single 10295 (243, false), .single 1258 (1003, false), .single 1254 (1001, false), .single 1270 (1009, false), .single 1274 (1011, false)], 17230⟩,
  ⟨[.single 19041 (2740, false), .single 18199 (3048, false), .single 12635 (2703, true), .single 12131 (2647, true), .single 12383 (2675, true), .single 12657 (2698, false), .single 12153 (2642, false), .single 12405 (2670, false)], 16628⟩,
  ⟨[.single 10235 (359, false), .single 10239 (367, false), .single 10237 (363, false), .single 1510 (1127, false), .single 1526 (1135, false), .single 1518 (1131, false)], 17246⟩,
  ⟨[.single 7020 (1848, true), .single 6827 (1827, true), .single 7050 (1844, false), .single 6861 (1823, false)], 19319⟩,
  ⟨[.single 10173 (235, false), .single 10177 (243, false), .single 1258 (1003, false), .single 1274 (1011, false)], 17230⟩,
  ⟨[.single 10225 (339, false), .single 19948 (1107, true)], 1469⟩,
  ⟨[.single 12363 (2672, true), .single 13054 (2749, true), .single 10867 (2511, true), .single 12674 (2707, true), .single 12405 (2670, false), .single 13098 (2747, false), .single 10957 (2509, false), .single 12720 (2705, false)], 16636⟩,
  ⟨[.single 10347 (347, false), .single 10335 (323, false), .single 10341 (337, false), .single 10343 (339, false), .single 1485 (1115, false), .single 1465 (1105, false), .single 1469 (1107, false)], 17242⟩,
  ⟨[.single 10755 (231, false), .single 10759 (235, false), .single 10757 (233, false), .single 10753 (229, false), .single 1640 (1191, false), .single 1648 (1195, false), .single 1644 (1193, false), .single 1636 (1189, false)], 17253⟩,
  ⟨[.single 5250 (99, false), .single 5253 (113, false), .single 5254 (115, false), .single 1464 (1105, false), .single 1468 (1107, false)], 17243⟩,
  ⟨[.single 10289 (233, false), .single 1644 (1193, false), .single 10291 (235, false), .single 1648 (1195, false), .single 4808 (157, false), .single 1683 (1213, false), .single 4800 (149, false), .single 1667 (1205, false), .single 7024 (135, false), .single 7022 (133, false), .single 7026 (141, false), .single 7028 (143, false), .single 1639 (1191, false), .single 1635 (1189, false), .single 1651 (1197, false), .single 1655 (1199, false)], 19925⟩]

private theorem payload4_pass : checkShared table 19963 payload4 = true := by
  decide +kernel

private theorem payload4_advance : PivotRup.Advances original 19963 19979 :=
  checkShared_advances payload4_pass

private def payload5 : List SharedStep := [
  ⟨[.single 5501 (97, false), .single 5502 (99, false), .single 5505 (113, false), .single 5506 (115, false), .single 1464 (1105, false), .single 1468 (1107, false)], 17241⟩,
  ⟨[.single 5511 (133, false), .single 5512 (135, false), .single 1635 (1189, false), .single 1639 (1191, false)], 17253⟩,
  ⟨[.single 5513 (145, false), .single 5510 (131, false), .single 5514 (147, false), .single 1659 (1201, false), .single 17252 (1203, true)], 1663⟩,
  ⟨[.shared 218, .single 18652 (3314, false), .single 18570 (3258, false), .single 18390 (3139, false), .single 18349 (3118, false), .single 18199 (3048, false), .single 18121 (2999, false), .single 17992 (2936, false), .single 17914 (2887, false), .shared 220, .single 13383 (2786, true), .single 12816 (2723, true), .single 11874 (2618, true), .single 11368 (2562, true), .single 10321 (2478, true), .single 10789 (2506, true), .single 10291 (2476, true), .single 10635 (2497, true), .single 10759 (2504, true), .single 11353 (2560, true), .single 11859 (2616, true), .single 12802 (2721, true), .single 13369 (2784, true), .single 16432 (2474, false), .single 10725 (2495, false), .single 16454 (2502, false), .single 11396 (2558, false), .single 11900 (2614, false), .single 12845 (2719, false), .single 13412 (2782, false)], 16631⟩,
  ⟨[.single 13383 (2786, true), .single 13369 (2784, true), .single 13412 (2782, false), .single 12816 (2723, true), .single 12802 (2721, true), .single 12845 (2719, false), .single 11368 (2562, true), .single 11353 (2560, true), .single 11396 (2558, false), .single 10321 (2478, true), .single 10291 (2476, true), .single 16432 (2474, false), .single 18611 (3286, false), .single 18506 (3216, false), .single 18435 (3167, false), .single 18033 (2950, false), .single 17953 (2901, false), .single 17825 (2838, false), .single 10699 (2501, true), .single 12141 (2648, true), .single 12454 (2683, true), .single 12647 (2704, true)], 19859⟩,
  ⟨[.shared 189, .shared 190, .single 18059 (2957, false), .single 18632 (3307, false), .single 18090 (2992, false), .single 19002 (2712, false), .single 18217 (3055, false), .single 18518 (3223, false), .single 12395 (2676, true), .single 13086 (2753, true), .single 10931 (2515, true), .single 12143 (2648, true), .single 10241 (2473, true), .single 12706 (2711, true), .single 10958 (2509, false)], 19958⟩,
  ⟨[.single 11130 (2536, true), .single 19943 (2530, true)], 11151⟩,
  ⟨[.single 10531 (2490, true), .single 12869 (2728, true), .single 13310 (2777, true), .single 10179 (2469, true), .single 11609 (2588, true), .single 12365 (2672, true), .single 16444 (2488, false), .single 12909 (2726, false), .single 13350 (2775, false), .single 10263 (2467, false), .single 11649 (2586, false), .single 12405 (2670, false)], 16638⟩,
  ⟨[.single 4346 (159, false), .single 1947 (1343, false), .single 4344 (157, false), .single 1943 (1341, false), .single 4340 (149, false), .single 1927 (1333, false), .single 4338 (143, false), .single 1915 (1327, false), .single 4336 (141, false), .single 1911 (1325, false), .single 4342 (151, false), .single 1931 (1335, false), .single 4332 (133, false), .single 1895 (1317, false), .single 4334 (135, false), .single 1899 (1319, false), .single 10697 (361, false), .single 10699 (363, false), .single 1904 (1321, false), .single 1908 (1323, false)], 17269⟩,
  ⟨[.single 10227 (343, false), .single 10231 (351, false), .single 10217 (323, false), .single 1087 (919, false), .single 1103 (927, false)], 17217⟩,
  ⟨[.single 10179 (247, false), .single 10183 (255, false), .single 892 (823, false), .single 908 (831, false)], 17205⟩,
  ⟨[.single 11874 (2618, true), .single 11854 (2616, true), .single 11900 (2614, false), .single 10789 (2506, true), .single 10749 (2504, true), .single 16454 (2502, false), .single 19061 (2768, false), .single 18293 (3104, false), .single 17883 (2880, false), .single 18971 (2684, false), .shared 219, .single 17786 (2824, false), .single 11387 (2564, true), .single 10591 (2494, true), .single 10359 (2480, true), .single 11639 (2592, true)], 19257⟩,
  ⟨[.single 4798 (147, false), .single 1923 (1331, false), .single 18308 (359, false), .single 18310 (357, false), .single 1900 (1319, false), .single 1896 (1317, false)], 19843⟩,
  ⟨[.single 10705 (377, false), .single 1546 (1145, false), .single 10699 (363, false), .single 1518 (1131, false), .single 10707 (379, false), .single 1550 (1147, false), .single 11639 (371, false), .single 19908 (1139, true)], 1534⟩,
  ⟨[.single 10705 (377, false), .single 1156 (953, false), .single 10699 (363, false), .single 1128 (939, false), .single 10707 (379, false), .single 1160 (955, false), .single 18105 (369, false), .single 18106 (371, false), .single 1140 (945, false), .single 1144 (947, false)], 17223⟩,
  ⟨[.single 10625 (217, false), .single 1221 (985, false), .single 10619 (203, false), .single 1193 (971, false), .single 10627 (219, false), .single 1225 (987, false), .single 18084 (209, false), .single 18083 (193, false), .single 18085 (195, false), .single 18086 (211, false), .single 1205 (977, false), .single 17226 (979, true)], 1209⟩]

private theorem payload5_pass : checkShared table 19979 payload5 = true := by
  decide +kernel

private theorem payload5_advance : PivotRup.Advances original 19979 19995 :=
  checkShared_advances payload5_pass

private def payload6 : List SharedStep := [
  ⟨[.single 11637 (359, false), .single 11636 (357, false), .single 1900 (1319, false), .single 1896 (1317, false)], 17269⟩,
  ⟨[.single 10569 (325, false), .single 10571 (327, false), .single 1831 (1285, false), .single 1835 (1287, false)], 17266⟩,
  ⟨[.single 10451 (2486, true), .single 19918 (2481, true)], 10499⟩,
  ⟨[.single 11194 (2543, true), .single 12645 (2704, true), .single 19918 (2698, true)], 12664⟩,
  ⟨[.single 10689 (345, false), .single 1481 (1113, false), .single 10687 (335, false), .single 1461 (1103, false), .single 10685 (333, false), .single 1457 (1101, false), .single 10681 (329, false), .single 1449 (1097, false), .single 10683 (331, false), .single 1453 (1099, false), .single 10693 (349, false), .single 1489 (1117, false), .single 11627 (323, false), .single 11629 (327, false), .single 19902 (1095, true)], 1445⟩,
  ⟨[.shared 189, .shared 190, .single 18059 (2957, false), .single 18632 (3307, false), .single 18090 (2992, false), .single 19002 (2712, false), .single 18319 (3111, false), .single 18518 (3223, false), .single 12111 (2644, true), .single 13306 (2777, true), .single 12135 (2647, true), .single 13078 (2752, true), .single 13330 (2780, true), .single 12387 (2675, true), .single 10915 (2514, true), .single 12698 (2710, true), .single 12153 (2642, false), .single 13350 (2775, false)], 19974⟩,
  ⟨[.single 4346 (159, false), .single 1752 (1247, false), .single 4344 (157, false), .single 1748 (1245, false), .single 4340 (149, false), .single 1732 (1237, false), .single 4338 (143, false), .single 1720 (1231, false), .single 4336 (141, false), .single 1716 (1229, false), .single 4342 (151, false), .single 1736 (1239, false), .single 4332 (133, false), .single 1700 (1221, false), .single 4334 (135, false), .single 1704 (1223, false), .single 17582 (129, false), .single 17585 (131, false)], 17258⟩,
  ⟨[.single 19092 (357, false), .single 1506 (1125, false), .single 19090 (359, false), .single 1510 (1127, false), .single 10711 (383, false), .single 1558 (1151, false), .single 10709 (381, false), .single 1554 (1149, false), .single 10705 (377, false), .single 1546 (1145, false), .single 10703 (367, false), .single 1526 (1135, false), .single 10701 (365, false), .single 1522 (1133, false), .single 10699 (363, false), .single 1518 (1131, false), .single 10697 (361, false), .single 1514 (1129, false), .single 10707 (379, false), .single 1550 (1147, false), .single 4784 (117, false), .single 4780 (113, false), .single 4786 (119, false), .single 4782 (115, false), .single 1537 (1141, false), .single 1529 (1137, false), .single 1541 (1143, false), .single 1533 (1139, false)], 17246⟩,
  ⟨[.single 10711 (383, false), .single 1558 (1151, false), .single 10709 (381, false), .single 1554 (1149, false), .single 10703 (367, false), .single 1526 (1135, false), .single 10701 (365, false), .single 1522 (1133, false), .single 10697 (361, false), .single 1514 (1129, false), .single 11637 (359, false), .single 19992 (1127, true)], 1510⟩,
  ⟨[.single 10705 (377, false), .single 1936 (1337, false), .single 10699 (363, false), .single 1908 (1323, false), .single 10697 (361, false), .single 1904 (1321, false), .single 10707 (379, false), .single 1940 (1339, false), .single 4346 (159, false), .single 1947 (1343, false), .single 4344 (157, false), .single 1943 (1341, false), .single 4340 (149, false), .single 1927 (1333, false), .single 4338 (143, false), .single 1915 (1327, false), .single 4336 (141, false), .single 1911 (1325, false), .single 4342 (151, false), .single 1931 (1335, false), .single 4332 (133, false), .single 1895 (1317, false), .single 4334 (135, false), .single 1899 (1319, false), .single 19029 (369, false), .single 19030 (371, false), .single 1920 (1329, false), .single 1924 (1331, false)], 17269⟩,
  ⟨[.shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 17582 (129, false), .single 17585 (131, false), .single 17583 (139, false), .single 17266 (1291, true)], 1842⟩,
  ⟨[.single 18663 (3321, false), .single 18580 (3265, false), .single 18475 (3195, false), .single 18372 (3125, false), .single 18222 (3055, false), .single 18017 (2943, false), .single 13446 (2793, true), .single 13072 (2751, true), .single 12568 (2695, true), .single 11937 (2625, true), .single 12576 (2696, true), .single 12324 (2668, true), .single 13080 (2752, true), .single 10921 (2514, true), .single 11693 (2598, true), .single 11945 (2626, true), .single 12828 (2724, true), .single 13454 (2794, true), .single 12599 (2691, false), .single 12347 (2663, false), .single 13103 (2747, false), .single 10957 (2509, false), .single 11717 (2593, false), .single 11969 (2621, false), .single 12851 (2719, false), .single 13481 (2789, false)], 16639⟩,
  ⟨[.shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 12131 (323, false), .single 12133 (331, false), .single 17265 (1291, true)], 1843⟩,
  ⟨[.shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 10217 (323, false), .single 10221 (331, false), .single 17265 (1291, true)], 1843⟩,
  ⟨[.single 18663 (3321, false), .single 18580 (3265, false), .single 18475 (3195, false), .single 18372 (3125, false), .single 18222 (3055, false), .single 18017 (2943, false), .single 13446 (2793, true), .single 12568 (2695, true), .single 12560 (2694, true), .single 12308 (2666, true), .single 13438 (2792, true), .single 12596 (2691, false), .single 12344 (2663, false), .single 13478 (2789, false)], 16639⟩,
  ⟨[.shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 17837 (331, false), .single 17840 (323, false), .single 1843 (1291, false)], 17265⟩]

private theorem payload6_pass : checkShared table 19995 payload6 = true := by
  decide +kernel

private theorem payload6_advance : PivotRup.Advances original 19995 20011 :=
  checkShared_advances payload6_pass

private def payload7 : List SharedStep := [
  ⟨[.single 4346 (159, false), .single 1947 (1343, false), .single 4344 (157, false), .single 1943 (1341, false), .single 4340 (149, false), .single 1927 (1333, false), .single 4338 (143, false), .single 1915 (1327, false), .single 4336 (141, false), .single 1911 (1325, false), .single 4342 (151, false), .single 1931 (1335, false), .single 4332 (133, false), .single 1895 (1317, false), .single 4334 (135, false), .single 1899 (1319, false), .single 12145 (379, false), .single 12141 (363, false), .single 12143 (371, false), .single 1940 (1339, false), .single 1908 (1323, false), .single 1924 (1331, false)], 17269⟩,
  ⟨[.single 12812 (2722, true), .single 20009 (2719, true)], 12848⟩,
  ⟨[.single 4346 (159, false), .single 1752 (1247, false), .single 4344 (157, false), .single 1748 (1245, false), .single 4340 (149, false), .single 1732 (1237, false), .single 4338 (143, false), .single 1720 (1231, false), .single 4336 (141, false), .single 1716 (1229, false), .single 4342 (151, false), .single 1736 (1239, false), .single 4332 (133, false), .single 1700 (1221, false), .single 4334 (135, false), .single 1704 (1223, false), .single 12115 (259, false), .single 12117 (267, false), .single 12119 (275, false), .single 12121 (283, false), .single 1713 (1227, false), .single 1729 (1235, false), .single 1745 (1243, false)], 17257⟩,
  ⟨[.single 4346 (159, false), .single 1752 (1247, false), .single 4344 (157, false), .single 1748 (1245, false), .single 4340 (149, false), .single 1732 (1237, false), .single 4338 (143, false), .single 1720 (1231, false), .single 4336 (141, false), .single 1716 (1229, false), .single 4342 (151, false), .single 1736 (1239, false), .single 4332 (133, false), .single 1700 (1221, false), .single 4334 (135, false), .single 1704 (1223, false), .single 10185 (259, false), .single 10189 (267, false), .single 10193 (275, false), .single 10197 (283, false), .single 1713 (1227, false), .single 1729 (1235, false), .single 1745 (1243, false)], 17257⟩,
  ⟨[.single 11694 (347, false), .single 1875 (1307, false), .single 11693 (345, false), .single 1871 (1305, false), .single 11689 (329, false), .single 1839 (1289, false), .single 11690 (331, false), .single 1843 (1291, false), .shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 10567 (323, false), .single 10573 (337, false), .single 17265 (1297, true)], 1855⟩,
  ⟨[.single 11670 (251, false), .single 1290 (1019, false), .single 11671 (253, false), .single 1294 (1021, false), .single 11672 (255, false), .single 1298 (1023, false), .single 11668 (239, false), .single 1266 (1007, false), .single 11667 (237, false), .single 1262 (1005, false), .single 11666 (235, false), .single 1258 (1003, false), .single 11669 (249, false), .single 1286 (1017, false), .single 10523 (231, false), .single 10525 (241, false), .single 10527 (243, false), .single 1250 (999, false), .single 1270 (1009, false), .single 1274 (1011, false)], 19913⟩,
  ⟨[.single 10575 (339, false), .single 20015 (1299, true)], 1859⟩,
  ⟨[.single 10517 (225, false)], 20016⟩,
  ⟨[.single 13314 (2778, true), .single 12371 (2673, true), .single 10883 (2512, true), .single 12682 (2708, true), .single 13353 (2775, false), .single 12408 (2670, false), .single 10960 (2509, false), .single 12723 (2705, false)], 16636⟩,
  ⟨[.shared 221, .shared 222, .shared 223, .shared 224, .shared 225, .shared 226, .shared 227, .shared 228, .single 12446 (331, false), .single 12450 (347, false), .single 1843 (1291, false), .single 1875 (1307, false)], 17265⟩,
  ⟨[.single 10229 (347, false), .single 20008 (1307, true)], 1875⟩,
  ⟨[.single 10225 (339, false), .single 20021 (1299, true)], 1859⟩,
  ⟨[.single 18192 (3048, false)], 19389⟩,
  ⟨[.single 10689 (345, false), .single 19802 (921, true)], 1091⟩,
  ⟨[.single 10881 (2512, true), .single 19124 (2509, true)], 10960⟩,
  ⟨[.single 10657 (281, false), .single 10659 (283, false), .single 961 (857, false), .single 965 (859, false)], 17211⟩]

private theorem payload7_pass : checkShared table 20011 payload7 = true := by
  decide +kernel

private theorem payload7_advance : PivotRup.Advances original 20011 20027 :=
  checkShared_advances payload7_pass

theorem advances : PivotRup.Advances original 19899 20027 :=
  (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans payload0_advance payload1_advance) (PivotRup.advances_trans payload2_advance payload3_advance)) (PivotRup.advances_trans (PivotRup.advances_trans payload4_advance payload5_advance) (PivotRup.advances_trans payload6_advance payload7_advance)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.Part007
