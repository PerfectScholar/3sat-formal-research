import ResidualCoupledPivotRupFramedPrefix
import ResidualPivotRupIndexedRestore
import ResidualCoupledArchiveBasis

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix

open PivotRup

set_option maxHeartbeats 0
set_option maxRecDepth 65536

def original (id : Nat) : KernelRup.Row :=
  if id < first then (CoupledArchive.rowAt id).getD [] else (derivedRows[id - first]?).getD []

private def index : RowIndex :=
  (.node 6858
    (.node 2155
      (.node 1299
        (.node 941
          (.node 558
            (.node 169
              (.node 127
                (.node 95
                  (.node 79
                    (.node 71
                      (.node 67
                        (.node 66
                          .leaf
                          .leaf)
                        (.node 69
                          .leaf
                          .leaf))
                      (.node 75
                        (.node 74
                          .leaf
                          .leaf)
                        (.node 77
                          .leaf
                          .leaf)))
                    (.node 87
                      (.node 83
                        (.node 82
                          .leaf
                          .leaf)
                        (.node 85
                          .leaf
                          .leaf))
                      (.node 91
                        (.node 90
                          .leaf
                          .leaf)
                        (.node 93
                          .leaf
                          .leaf))))
                  (.node 111
                    (.node 103
                      (.node 99
                        (.node 98
                          .leaf
                          .leaf)
                        (.node 101
                          .leaf
                          .leaf))
                      (.node 107
                        (.node 106
                          .leaf
                          .leaf)
                        (.node 109
                          .leaf
                          .leaf)))
                    (.node 119
                      (.node 115
                        (.node 114
                          .leaf
                          .leaf)
                        (.node 117
                          .leaf
                          .leaf))
                      (.node 123
                        (.node 122
                          .leaf
                          .leaf)
                        (.node 125
                          .leaf
                          .leaf)))))
                (.node 150
                  (.node 139
                    (.node 134
                      (.node 131
                        (.node 129
                          .leaf
                          .leaf)
                        (.node 133
                          .leaf
                          .leaf))
                      (.node 136
                        (.node 135
                          .leaf
                          .leaf)
                        (.node 137
                          .leaf
                          .leaf)))
                    (.node 144
                      (.node 142
                        (.node 140
                          .leaf
                          .leaf)
                        (.node 143
                          .leaf
                          .leaf))
                      (.node 147
                        (.node 145
                          .leaf
                          .leaf)
                        (.node 149
                          .leaf
                          .leaf))))
                  (.node 160
                    (.node 155
                      (.node 152
                        (.node 151
                          .leaf
                          .leaf)
                        (.node 153
                          .leaf
                          .leaf))
                      (.node 158
                        (.node 156
                          .leaf
                          .leaf)
                        (.node 159
                          .leaf
                          .leaf)))
                    (.node 166
                      (.node 163
                        (.node 161
                          .leaf
                          .leaf)
                        (.node 164
                          .leaf
                          .leaf))
                      (.node 168
                        (.node 167
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 296
                (.node 192
                  (.node 182
                    (.node 175
                      (.node 172
                        (.node 171
                          .leaf
                          .leaf)
                        (.node 174
                          .leaf
                          .leaf))
                      (.node 179
                        (.node 176
                          .leaf
                          .leaf)
                        (.node 180
                          .leaf
                          .leaf)))
                    (.node 187
                      (.node 184
                        (.node 183
                          .leaf
                          .leaf)
                        (.node 185
                          .leaf
                          .leaf))
                      (.node 190
                        (.node 188
                          .leaf
                          .leaf)
                        (.node 191
                          .leaf
                          .leaf))))
                  (.node 274
                    (.node 264
                      (.node 194
                        (.node 193
                          .leaf
                          .leaf)
                        (.node 263
                          .leaf
                          .leaf))
                      (.node 270
                        (.node 266
                          .leaf
                          .leaf)
                        (.node 272
                          .leaf
                          .leaf)))
                    (.node 286
                      (.node 280
                        (.node 279
                          .leaf
                          .leaf)
                        (.node 282
                          .leaf
                          .leaf))
                      (.node 290
                        (.node 288
                          .leaf
                          .leaf)
                        (.node 294
                          .leaf
                          .leaf)))))
                (.node 529
                  (.node 318
                    (.node 306
                      (.node 302
                        (.node 298
                          .leaf
                          .leaf)
                        (.node 304
                          .leaf
                          .leaf))
                      (.node 312
                        (.node 310
                          .leaf
                          .leaf)
                        (.node 314
                          .leaf
                          .leaf)))
                    (.node 521
                      (.node 322
                        (.node 320
                          .leaf
                          .leaf)
                        (.node 324
                          .leaf
                          .leaf))
                      (.node 524
                        (.node 523
                          .leaf
                          .leaf)
                        (.node 526
                          .leaf
                          .leaf))))
                  (.node 545
                    (.node 537
                      (.node 532
                        (.node 530
                          .leaf
                          .leaf)
                        (.node 534
                          .leaf
                          .leaf))
                      (.node 540
                        (.node 539
                          .leaf
                          .leaf)
                        (.node 542
                          .leaf
                          .leaf)))
                    (.node 553
                      (.node 548
                        (.node 546
                          .leaf
                          .leaf)
                        (.node 550
                          .leaf
                          .leaf))
                      (.node 556
                        (.node 554
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 847
              (.node 804
                (.node 783
                  (.node 574
                    (.node 566
                      (.node 562
                        (.node 561
                          .leaf
                          .leaf)
                        (.node 564
                          .leaf
                          .leaf))
                      (.node 570
                        (.node 569
                          .leaf
                          .leaf)
                        (.node 572
                          .leaf
                          .leaf)))
                    (.node 582
                      (.node 578
                        (.node 577
                          .leaf
                          .leaf)
                        (.node 580
                          .leaf
                          .leaf))
                      (.node 780
                        (.node 584
                          .leaf
                          .leaf)
                        (.node 782
                          .leaf
                          .leaf))))
                  (.node 794
                    (.node 788
                      (.node 786
                        (.node 784
                          .leaf
                          .leaf)
                        (.node 787
                          .leaf
                          .leaf))
                      (.node 791
                        (.node 790
                          .leaf
                          .leaf)
                        (.node 792
                          .leaf
                          .leaf)))
                    (.node 799
                      (.node 796
                        (.node 795
                          .leaf
                          .leaf)
                        (.node 798
                          .leaf
                          .leaf))
                      (.node 802
                        (.node 800
                          .leaf
                          .leaf)
                        (.node 803
                          .leaf
                          .leaf)))))
                (.node 826
                  (.node 815
                    (.node 810
                      (.node 807
                        (.node 806
                          .leaf
                          .leaf)
                        (.node 808
                          .leaf
                          .leaf))
                      (.node 812
                        (.node 811
                          .leaf
                          .leaf)
                        (.node 814
                          .leaf
                          .leaf)))
                    (.node 820
                      (.node 818
                        (.node 816
                          .leaf
                          .leaf)
                        (.node 819
                          .leaf
                          .leaf))
                      (.node 823
                        (.node 822
                          .leaf
                          .leaf)
                        (.node 824
                          .leaf
                          .leaf))))
                  (.node 838
                    (.node 832
                      (.node 828
                        (.node 827
                          .leaf
                          .leaf)
                        (.node 831
                          .leaf
                          .leaf))
                      (.node 835
                        (.node 834
                          .leaf
                          .leaf)
                        (.node 836
                          .leaf
                          .leaf)))
                    (.node 843
                      (.node 840
                        (.node 839
                          .leaf
                          .leaf)
                        (.node 842
                          .leaf
                          .leaf))
                      (.node 845
                        (.node 844
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 893
                (.node 868
                  (.node 857
                    (.node 852
                      (.node 849
                        (.node 848
                          .leaf
                          .leaf)
                        (.node 851
                          .leaf
                          .leaf))
                      (.node 855
                        (.node 853
                          .leaf
                          .leaf)
                        (.node 856
                          .leaf
                          .leaf)))
                    (.node 863
                      (.node 860
                        (.node 859
                          .leaf
                          .leaf)
                        (.node 861
                          .leaf
                          .leaf))
                      (.node 865
                        (.node 864
                          .leaf
                          .leaf)
                        (.node 867
                          .leaf
                          .leaf))))
                  (.node 880
                    (.node 873
                      (.node 871
                        (.node 869
                          .leaf
                          .leaf)
                        (.node 872
                          .leaf
                          .leaf))
                      (.node 876
                        (.node 875
                          .leaf
                          .leaf)
                        (.node 877
                          .leaf
                          .leaf)))
                    (.node 887
                      (.node 884
                        (.node 881
                          .leaf
                          .leaf)
                        (.node 885
                          .leaf
                          .leaf))
                      (.node 889
                        (.node 888
                          .leaf
                          .leaf)
                        (.node 892
                          .leaf
                          .leaf)))))
                (.node 920
                  (.node 905
                    (.node 900
                      (.node 896
                        (.node 895
                          .leaf
                          .leaf)
                        (.node 897
                          .leaf
                          .leaf))
                      (.node 903
                        (.node 901
                          .leaf
                          .leaf)
                        (.node 904
                          .leaf
                          .leaf)))
                    (.node 912
                      (.node 909
                        (.node 908
                          .leaf
                          .leaf)
                        (.node 910
                          .leaf
                          .leaf))
                      (.node 916
                        (.node 914
                          .leaf
                          .leaf)
                        (.node 918
                          .leaf
                          .leaf))))
                  (.node 932
                    (.node 926
                      (.node 922
                        (.node 921
                          .leaf
                          .leaf)
                        (.node 924
                          .leaf
                          .leaf))
                      (.node 929
                        (.node 928
                          .leaf
                          .leaf)
                        (.node 930
                          .leaf
                          .leaf)))
                    (.node 937
                      (.node 934
                        (.node 933
                          .leaf
                          .leaf)
                        (.node 936
                          .leaf
                          .leaf))
                      (.node 940
                        (.node 938
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 1120
            (.node 1033
              (.node 987
                (.node 965
                  (.node 953
                    (.node 946
                      (.node 944
                        (.node 942
                          .leaf
                          .leaf)
                        (.node 945
                          .leaf
                          .leaf))
                      (.node 950
                        (.node 949
                          .leaf
                          .leaf)
                        (.node 952
                          .leaf
                          .leaf)))
                    (.node 958
                      (.node 956
                        (.node 954
                          .leaf
                          .leaf)
                        (.node 957
                          .leaf
                          .leaf))
                      (.node 961
                        (.node 960
                          .leaf
                          .leaf)
                        (.node 962
                          .leaf
                          .leaf))))
                  (.node 977
                    (.node 970
                      (.node 968
                        (.node 966
                          .leaf
                          .leaf)
                        (.node 969
                          .leaf
                          .leaf))
                      (.node 974
                        (.node 973
                          .leaf
                          .leaf)
                        (.node 975
                          .leaf
                          .leaf)))
                    (.node 982
                      (.node 979
                        (.node 978
                          .leaf
                          .leaf)
                        (.node 981
                          .leaf
                          .leaf))
                      (.node 985
                        (.node 983
                          .leaf
                          .leaf)
                        (.node 986
                          .leaf
                          .leaf)))))
                (.node 1009
                  (.node 998
                    (.node 993
                      (.node 990
                        (.node 989
                          .leaf
                          .leaf)
                        (.node 991
                          .leaf
                          .leaf))
                      (.node 995
                        (.node 994
                          .leaf
                          .leaf)
                        (.node 997
                          .leaf
                          .leaf)))
                    (.node 1003
                      (.node 1001
                        (.node 999
                          .leaf
                          .leaf)
                        (.node 1002
                          .leaf
                          .leaf))
                      (.node 1006
                        (.node 1005
                          .leaf
                          .leaf)
                        (.node 1007
                          .leaf
                          .leaf))))
                  (.node 1022
                    (.node 1015
                      (.node 1011
                        (.node 1010
                          .leaf
                          .leaf)
                        (.node 1014
                          .leaf
                          .leaf))
                      (.node 1018
                        (.node 1017
                          .leaf
                          .leaf)
                        (.node 1019
                          .leaf
                          .leaf)))
                    (.node 1027
                      (.node 1025
                        (.node 1023
                          .leaf
                          .leaf)
                        (.node 1026
                          .leaf
                          .leaf))
                      (.node 1031
                        (.node 1030
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 1076
                (.node 1055
                  (.node 1044
                    (.node 1039
                      (.node 1035
                        (.node 1034
                          .leaf
                          .leaf)
                        (.node 1038
                          .leaf
                          .leaf))
                      (.node 1042
                        (.node 1040
                          .leaf
                          .leaf)
                        (.node 1043
                          .leaf
                          .leaf)))
                    (.node 1050
                      (.node 1047
                        (.node 1046
                          .leaf
                          .leaf)
                        (.node 1048
                          .leaf
                          .leaf))
                      (.node 1052
                        (.node 1051
                          .leaf
                          .leaf)
                        (.node 1054
                          .leaf
                          .leaf))))
                  (.node 1066
                    (.node 1060
                      (.node 1058
                        (.node 1056
                          .leaf
                          .leaf)
                        (.node 1059
                          .leaf
                          .leaf))
                      (.node 1063
                        (.node 1062
                          .leaf
                          .leaf)
                        (.node 1064
                          .leaf
                          .leaf)))
                    (.node 1071
                      (.node 1068
                        (.node 1067
                          .leaf
                          .leaf)
                        (.node 1070
                          .leaf
                          .leaf))
                      (.node 1074
                        (.node 1072
                          .leaf
                          .leaf)
                        (.node 1075
                          .leaf
                          .leaf)))))
                (.node 1099
                  (.node 1087
                    (.node 1082
                      (.node 1079
                        (.node 1078
                          .leaf
                          .leaf)
                        (.node 1080
                          .leaf
                          .leaf))
                      (.node 1084
                        (.node 1083
                          .leaf
                          .leaf)
                        (.node 1086
                          .leaf
                          .leaf)))
                    (.node 1092
                      (.node 1090
                        (.node 1088
                          .leaf
                          .leaf)
                        (.node 1091
                          .leaf
                          .leaf))
                      (.node 1096
                        (.node 1095
                          .leaf
                          .leaf)
                        (.node 1098
                          .leaf
                          .leaf))))
                  (.node 1111
                    (.node 1105
                      (.node 1103
                        (.node 1100
                          .leaf
                          .leaf)
                        (.node 1104
                          .leaf
                          .leaf))
                      (.node 1108
                        (.node 1107
                          .leaf
                          .leaf)
                        (.node 1109
                          .leaf
                          .leaf)))
                    (.node 1116
                      (.node 1113
                        (.node 1112
                          .leaf
                          .leaf)
                        (.node 1115
                          .leaf
                          .leaf))
                      (.node 1119
                        (.node 1117
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 1206
              (.node 1164
                (.node 1141
                  (.node 1131
                    (.node 1125
                      (.node 1123
                        (.node 1121
                          .leaf
                          .leaf)
                        (.node 1124
                          .leaf
                          .leaf))
                      (.node 1128
                        (.node 1127
                          .leaf
                          .leaf)
                        (.node 1129
                          .leaf
                          .leaf)))
                    (.node 1136
                      (.node 1133
                        (.node 1132
                          .leaf
                          .leaf)
                        (.node 1135
                          .leaf
                          .leaf))
                      (.node 1139
                        (.node 1137
                          .leaf
                          .leaf)
                        (.node 1140
                          .leaf
                          .leaf))))
                  (.node 1152
                    (.node 1147
                      (.node 1144
                        (.node 1143
                          .leaf
                          .leaf)
                        (.node 1145
                          .leaf
                          .leaf))
                      (.node 1149
                        (.node 1148
                          .leaf
                          .leaf)
                        (.node 1151
                          .leaf
                          .leaf)))
                    (.node 1157
                      (.node 1155
                        (.node 1153
                          .leaf
                          .leaf)
                        (.node 1156
                          .leaf
                          .leaf))
                      (.node 1160
                        (.node 1159
                          .leaf
                          .leaf)
                        (.node 1161
                          .leaf
                          .leaf)))))
                (.node 1186
                  (.node 1176
                    (.node 1170
                      (.node 1168
                        (.node 1165
                          .leaf
                          .leaf)
                        (.node 1169
                          .leaf
                          .leaf))
                      (.node 1173
                        (.node 1172
                          .leaf
                          .leaf)
                        (.node 1174
                          .leaf
                          .leaf)))
                    (.node 1181
                      (.node 1178
                        (.node 1177
                          .leaf
                          .leaf)
                        (.node 1180
                          .leaf
                          .leaf))
                      (.node 1184
                        (.node 1182
                          .leaf
                          .leaf)
                        (.node 1185
                          .leaf
                          .leaf))))
                  (.node 1197
                    (.node 1192
                      (.node 1189
                        (.node 1188
                          .leaf
                          .leaf)
                        (.node 1190
                          .leaf
                          .leaf))
                      (.node 1194
                        (.node 1193
                          .leaf
                          .leaf)
                        (.node 1196
                          .leaf
                          .leaf)))
                    (.node 1202
                      (.node 1200
                        (.node 1198
                          .leaf
                          .leaf)
                        (.node 1201
                          .leaf
                          .leaf))
                      (.node 1205
                        (.node 1204
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 1250
                (.node 1228
                  (.node 1217
                    (.node 1212
                      (.node 1209
                        (.node 1208
                          .leaf
                          .leaf)
                        (.node 1210
                          .leaf
                          .leaf))
                      (.node 1214
                        (.node 1213
                          .leaf
                          .leaf)
                        (.node 1216
                          .leaf
                          .leaf)))
                    (.node 1222
                      (.node 1220
                        (.node 1218
                          .leaf
                          .leaf)
                        (.node 1221
                          .leaf
                          .leaf))
                      (.node 1225
                        (.node 1224
                          .leaf
                          .leaf)
                        (.node 1226
                          .leaf
                          .leaf))))
                  (.node 1238
                    (.node 1233
                      (.node 1230
                        (.node 1229
                          .leaf
                          .leaf)
                        (.node 1232
                          .leaf
                          .leaf))
                      (.node 1235
                        (.node 1234
                          .leaf
                          .leaf)
                        (.node 1237
                          .leaf
                          .leaf)))
                    (.node 1243
                      (.node 1241
                        (.node 1239
                          .leaf
                          .leaf)
                        (.node 1242
                          .leaf
                          .leaf))
                      (.node 1247
                        (.node 1245
                          .leaf
                          .leaf)
                        (.node 1249
                          .leaf
                          .leaf)))))
                (.node 1274
                  (.node 1261
                    (.node 1255
                      (.node 1253
                        (.node 1251
                          .leaf
                          .leaf)
                        (.node 1254
                          .leaf
                          .leaf))
                      (.node 1258
                        (.node 1257
                          .leaf
                          .leaf)
                        (.node 1259
                          .leaf
                          .leaf)))
                    (.node 1267
                      (.node 1265
                        (.node 1263
                          .leaf
                          .leaf)
                        (.node 1266
                          .leaf
                          .leaf))
                      (.node 1270
                        (.node 1269
                          .leaf
                          .leaf)
                        (.node 1271
                          .leaf
                          .leaf))))
                  (.node 1287
                    (.node 1282
                      (.node 1277
                        (.node 1275
                          .leaf
                          .leaf)
                        (.node 1279
                          .leaf
                          .leaf))
                      (.node 1285
                        (.node 1283
                          .leaf
                          .leaf)
                        (.node 1286
                          .leaf
                          .leaf)))
                    (.node 1294
                      (.node 1291
                        (.node 1290
                          .leaf
                          .leaf)
                        (.node 1293
                          .leaf
                          .leaf))
                      (.node 1298
                        (.node 1295
                          .leaf
                          .leaf)
                        .leaf))))))))
        (.node 1694
          (.node 1506
            (.node 1420
              (.node 1379
                (.node 1348
                  (.node 1324
                    (.node 1310
                      (.node 1304
                        (.node 1300
                          .leaf
                          .leaf)
                        (.node 1308
                          .leaf
                          .leaf))
                      (.node 1316
                        (.node 1312
                          .leaf
                          .leaf)
                        (.node 1320
                          .leaf
                          .leaf)))
                    (.node 1336
                      (.node 1328
                        (.node 1326
                          .leaf
                          .leaf)
                        (.node 1332
                          .leaf
                          .leaf))
                      (.node 1342
                        (.node 1340
                          .leaf
                          .leaf)
                        (.node 1344
                          .leaf
                          .leaf))))
                  (.node 1368
                    (.node 1360
                      (.node 1356
                        (.node 1352
                          .leaf
                          .leaf)
                        (.node 1359
                          .leaf
                          .leaf))
                      (.node 1365
                        (.node 1364
                          .leaf
                          .leaf)
                        (.node 1367
                          .leaf
                          .leaf)))
                    (.node 1373
                      (.node 1371
                        (.node 1369
                          .leaf
                          .leaf)
                        (.node 1372
                          .leaf
                          .leaf))
                      (.node 1376
                        (.node 1375
                          .leaf
                          .leaf)
                        (.node 1377
                          .leaf
                          .leaf)))))
                (.node 1400
                  (.node 1389
                    (.node 1384
                      (.node 1381
                        (.node 1380
                          .leaf
                          .leaf)
                        (.node 1383
                          .leaf
                          .leaf))
                      (.node 1387
                        (.node 1385
                          .leaf
                          .leaf)
                        (.node 1388
                          .leaf
                          .leaf)))
                    (.node 1395
                      (.node 1392
                        (.node 1391
                          .leaf
                          .leaf)
                        (.node 1393
                          .leaf
                          .leaf))
                      (.node 1397
                        (.node 1396
                          .leaf
                          .leaf)
                        (.node 1399
                          .leaf
                          .leaf))))
                  (.node 1411
                    (.node 1405
                      (.node 1403
                        (.node 1401
                          .leaf
                          .leaf)
                        (.node 1404
                          .leaf
                          .leaf))
                      (.node 1408
                        (.node 1407
                          .leaf
                          .leaf)
                        (.node 1409
                          .leaf
                          .leaf)))
                    (.node 1416
                      (.node 1413
                        (.node 1412
                          .leaf
                          .leaf)
                        (.node 1415
                          .leaf
                          .leaf))
                      (.node 1419
                        (.node 1417
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 1464
                (.node 1442
                  (.node 1432
                    (.node 1425
                      (.node 1423
                        (.node 1421
                          .leaf
                          .leaf)
                        (.node 1424
                          .leaf
                          .leaf))
                      (.node 1429
                        (.node 1428
                          .leaf
                          .leaf)
                        (.node 1430
                          .leaf
                          .leaf)))
                    (.node 1437
                      (.node 1434
                        (.node 1433
                          .leaf
                          .leaf)
                        (.node 1436
                          .leaf
                          .leaf))
                      (.node 1440
                        (.node 1438
                          .leaf
                          .leaf)
                        (.node 1441
                          .leaf
                          .leaf))))
                  (.node 1453
                    (.node 1448
                      (.node 1445
                        (.node 1444
                          .leaf
                          .leaf)
                        (.node 1446
                          .leaf
                          .leaf))
                      (.node 1450
                        (.node 1449
                          .leaf
                          .leaf)
                        (.node 1452
                          .leaf
                          .leaf)))
                    (.node 1458
                      (.node 1456
                        (.node 1454
                          .leaf
                          .leaf)
                        (.node 1457
                          .leaf
                          .leaf))
                      (.node 1461
                        (.node 1460
                          .leaf
                          .leaf)
                        (.node 1462
                          .leaf
                          .leaf)))))
                (.node 1486
                  (.node 1474
                    (.node 1469
                      (.node 1466
                        (.node 1465
                          .leaf
                          .leaf)
                        (.node 1468
                          .leaf
                          .leaf))
                      (.node 1472
                        (.node 1470
                          .leaf
                          .leaf)
                        (.node 1473
                          .leaf
                          .leaf)))
                    (.node 1480
                      (.node 1477
                        (.node 1476
                          .leaf
                          .leaf)
                        (.node 1478
                          .leaf
                          .leaf))
                      (.node 1482
                        (.node 1481
                          .leaf
                          .leaf)
                        (.node 1485
                          .leaf
                          .leaf))))
                  (.node 1497
                    (.node 1492
                      (.node 1489
                        (.node 1488
                          .leaf
                          .leaf)
                        (.node 1490
                          .leaf
                          .leaf))
                      (.node 1494
                        (.node 1493
                          .leaf
                          .leaf)
                        (.node 1495
                          .leaf
                          .leaf)))
                    (.node 1502
                      (.node 1499
                        (.node 1498
                          .leaf
                          .leaf)
                        (.node 1501
                          .leaf
                          .leaf))
                      (.node 1505
                        (.node 1503
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 1594
              (.node 1550
                (.node 1527
                  (.node 1517
                    (.node 1511
                      (.node 1509
                        (.node 1507
                          .leaf
                          .leaf)
                        (.node 1510
                          .leaf
                          .leaf))
                      (.node 1514
                        (.node 1513
                          .leaf
                          .leaf)
                        (.node 1515
                          .leaf
                          .leaf)))
                    (.node 1522
                      (.node 1519
                        (.node 1518
                          .leaf
                          .leaf)
                        (.node 1521
                          .leaf
                          .leaf))
                      (.node 1525
                        (.node 1523
                          .leaf
                          .leaf)
                        (.node 1526
                          .leaf
                          .leaf))))
                  (.node 1538
                    (.node 1533
                      (.node 1530
                        (.node 1529
                          .leaf
                          .leaf)
                        (.node 1531
                          .leaf
                          .leaf))
                      (.node 1535
                        (.node 1534
                          .leaf
                          .leaf)
                        (.node 1537
                          .leaf
                          .leaf)))
                    (.node 1543
                      (.node 1541
                        (.node 1539
                          .leaf
                          .leaf)
                        (.node 1542
                          .leaf
                          .leaf))
                      (.node 1546
                        (.node 1545
                          .leaf
                          .leaf)
                        (.node 1547
                          .leaf
                          .leaf)))))
                (.node 1574
                  (.node 1562
                    (.node 1555
                      (.node 1553
                        (.node 1551
                          .leaf
                          .leaf)
                        (.node 1554
                          .leaf
                          .leaf))
                      (.node 1559
                        (.node 1558
                          .leaf
                          .leaf)
                        (.node 1560
                          .leaf
                          .leaf)))
                    (.node 1568
                      (.node 1566
                        (.node 1564
                          .leaf
                          .leaf)
                        (.node 1567
                          .leaf
                          .leaf))
                      (.node 1571
                        (.node 1570
                          .leaf
                          .leaf)
                        (.node 1572
                          .leaf
                          .leaf))))
                  (.node 1584
                    (.node 1579
                      (.node 1576
                        (.node 1575
                          .leaf
                          .leaf)
                        (.node 1578
                          .leaf
                          .leaf))
                      (.node 1582
                        (.node 1580
                          .leaf
                          .leaf)
                        (.node 1583
                          .leaf
                          .leaf)))
                    (.node 1590
                      (.node 1587
                        (.node 1586
                          .leaf
                          .leaf)
                        (.node 1588
                          .leaf
                          .leaf))
                      (.node 1592
                        (.node 1591
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 1640
                (.node 1615
                  (.node 1604
                    (.node 1599
                      (.node 1596
                        (.node 1595
                          .leaf
                          .leaf)
                        (.node 1598
                          .leaf
                          .leaf))
                      (.node 1602
                        (.node 1600
                          .leaf
                          .leaf)
                        (.node 1603
                          .leaf
                          .leaf)))
                    (.node 1610
                      (.node 1607
                        (.node 1606
                          .leaf
                          .leaf)
                        (.node 1608
                          .leaf
                          .leaf))
                      (.node 1612
                        (.node 1611
                          .leaf
                          .leaf)
                        (.node 1614
                          .leaf
                          .leaf))))
                  (.node 1625
                    (.node 1620
                      (.node 1618
                        (.node 1616
                          .leaf
                          .leaf)
                        (.node 1619
                          .leaf
                          .leaf))
                      (.node 1623
                        (.node 1622
                          .leaf
                          .leaf)
                        (.node 1624
                          .leaf
                          .leaf)))
                    (.node 1633
                      (.node 1629
                        (.node 1628
                          .leaf
                          .leaf)
                        (.node 1632
                          .leaf
                          .leaf))
                      (.node 1636
                        (.node 1635
                          .leaf
                          .leaf)
                        (.node 1637
                          .leaf
                          .leaf)))))
                (.node 1668
                  (.node 1653
                    (.node 1648
                      (.node 1644
                        (.node 1641
                          .leaf
                          .leaf)
                        (.node 1645
                          .leaf
                          .leaf))
                      (.node 1651
                        (.node 1649
                          .leaf
                          .leaf)
                        (.node 1652
                          .leaf
                          .leaf)))
                    (.node 1661
                      (.node 1657
                        (.node 1656
                          .leaf
                          .leaf)
                        (.node 1660
                          .leaf
                          .leaf))
                      (.node 1665
                        (.node 1664
                          .leaf
                          .leaf)
                        (.node 1667
                          .leaf
                          .leaf))))
                  (.node 1683
                    (.node 1676
                      (.node 1672
                        (.node 1669
                          .leaf
                          .leaf)
                        (.node 1673
                          .leaf
                          .leaf))
                      (.node 1680
                        (.node 1677
                          .leaf
                          .leaf)
                        (.node 1681
                          .leaf
                          .leaf)))
                    (.node 1689
                      (.node 1685
                        (.node 1684
                          .leaf
                          .leaf)
                        (.node 1688
                          .leaf
                          .leaf))
                      (.node 1692
                        (.node 1690
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 1945
            (.node 1810
              (.node 1769
                (.node 1738
                  (.node 1717
                    (.node 1706
                      (.node 1700
                        (.node 1698
                          .leaf
                          .leaf)
                        (.node 1702
                          .leaf
                          .leaf))
                      (.node 1710
                        (.node 1709
                          .leaf
                          .leaf)
                        (.node 1714
                          .leaf
                          .leaf)))
                    (.node 1726
                      (.node 1722
                        (.node 1718
                          .leaf
                          .leaf)
                        (.node 1724
                          .leaf
                          .leaf))
                      (.node 1732
                        (.node 1730
                          .leaf
                          .leaf)
                        (.node 1734
                          .leaf
                          .leaf))))
                  (.node 1757
                    (.node 1748
                      (.node 1742
                        (.node 1740
                          .leaf
                          .leaf)
                        (.node 1746
                          .leaf
                          .leaf))
                      (.node 1754
                        (.node 1750
                          .leaf
                          .leaf)
                        (.node 1755
                          .leaf
                          .leaf)))
                    (.node 1762
                      (.node 1759
                        (.node 1758
                          .leaf
                          .leaf)
                        (.node 1761
                          .leaf
                          .leaf))
                      (.node 1765
                        (.node 1763
                          .leaf
                          .leaf)
                        (.node 1767
                          .leaf
                          .leaf)))))
                (.node 1790
                  (.node 1779
                    (.node 1774
                      (.node 1771
                        (.node 1770
                          .leaf
                          .leaf)
                        (.node 1773
                          .leaf
                          .leaf))
                      (.node 1777
                        (.node 1775
                          .leaf
                          .leaf)
                        (.node 1778
                          .leaf
                          .leaf)))
                    (.node 1785
                      (.node 1782
                        (.node 1781
                          .leaf
                          .leaf)
                        (.node 1783
                          .leaf
                          .leaf))
                      (.node 1787
                        (.node 1786
                          .leaf
                          .leaf)
                        (.node 1789
                          .leaf
                          .leaf))))
                  (.node 1801
                    (.node 1795
                      (.node 1793
                        (.node 1791
                          .leaf
                          .leaf)
                        (.node 1794
                          .leaf
                          .leaf))
                      (.node 1798
                        (.node 1797
                          .leaf
                          .leaf)
                        (.node 1799
                          .leaf
                          .leaf)))
                    (.node 1806
                      (.node 1803
                        (.node 1802
                          .leaf
                          .leaf)
                        (.node 1805
                          .leaf
                          .leaf))
                      (.node 1809
                        (.node 1807
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 1862
                (.node 1836
                  (.node 1822
                    (.node 1815
                      (.node 1813
                        (.node 1811
                          .leaf
                          .leaf)
                        (.node 1814
                          .leaf
                          .leaf))
                      (.node 1819
                        (.node 1818
                          .leaf
                          .leaf)
                        (.node 1820
                          .leaf
                          .leaf)))
                    (.node 1830
                      (.node 1826
                        (.node 1824
                          .leaf
                          .leaf)
                        (.node 1828
                          .leaf
                          .leaf))
                      (.node 1834
                        (.node 1832
                          .leaf
                          .leaf)
                        (.node 1835
                          .leaf
                          .leaf))))
                  (.node 1850
                    (.node 1843
                      (.node 1840
                        (.node 1838
                          .leaf
                          .leaf)
                        (.node 1842
                          .leaf
                          .leaf))
                      (.node 1846
                        (.node 1844
                          .leaf
                          .leaf)
                        (.node 1848
                          .leaf
                          .leaf)))
                    (.node 1856
                      (.node 1852
                        (.node 1851
                          .leaf
                          .leaf)
                        (.node 1854
                          .leaf
                          .leaf))
                      (.node 1859
                        (.node 1858
                          .leaf
                          .leaf)
                        (.node 1860
                          .leaf
                          .leaf)))))
                (.node 1885
                  (.node 1874
                    (.node 1867
                      (.node 1864
                        (.node 1863
                          .leaf
                          .leaf)
                        (.node 1866
                          .leaf
                          .leaf))
                      (.node 1870
                        (.node 1868
                          .leaf
                          .leaf)
                        (.node 1872
                          .leaf
                          .leaf)))
                    (.node 1880
                      (.node 1876
                        (.node 1875
                          .leaf
                          .leaf)
                        (.node 1878
                          .leaf
                          .leaf))
                      (.node 1883
                        (.node 1882
                          .leaf
                          .leaf)
                        (.node 1884
                          .leaf
                          .leaf))))
                  (.node 1917
                    (.node 1901
                      (.node 1893
                        (.node 1889
                          .leaf
                          .leaf)
                        (.node 1897
                          .leaf
                          .leaf))
                      (.node 1909
                        (.node 1905
                          .leaf
                          .leaf)
                        (.node 1913
                          .leaf
                          .leaf)))
                    (.node 1933
                      (.node 1925
                        (.node 1921
                          .leaf
                          .leaf)
                        (.node 1929
                          .leaf
                          .leaf))
                      (.node 1941
                        (.node 1937
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 2057
              (.node 1992
                (.node 1970
                  (.node 1960
                    (.node 1954
                      (.node 1950
                        (.node 1949
                          .leaf
                          .leaf)
                        (.node 1952
                          .leaf
                          .leaf))
                      (.node 1957
                        (.node 1956
                          .leaf
                          .leaf)
                        (.node 1958
                          .leaf
                          .leaf)))
                    (.node 1965
                      (.node 1962
                        (.node 1961
                          .leaf
                          .leaf)
                        (.node 1964
                          .leaf
                          .leaf))
                      (.node 1968
                        (.node 1966
                          .leaf
                          .leaf)
                        (.node 1969
                          .leaf
                          .leaf))))
                  (.node 1981
                    (.node 1976
                      (.node 1973
                        (.node 1972
                          .leaf
                          .leaf)
                        (.node 1974
                          .leaf
                          .leaf))
                      (.node 1978
                        (.node 1977
                          .leaf
                          .leaf)
                        (.node 1980
                          .leaf
                          .leaf)))
                    (.node 1986
                      (.node 1984
                        (.node 1982
                          .leaf
                          .leaf)
                        (.node 1985
                          .leaf
                          .leaf))
                      (.node 1989
                        (.node 1988
                          .leaf
                          .leaf)
                        (.node 1990
                          .leaf
                          .leaf)))))
                (.node 2013
                  (.node 2002
                    (.node 1997
                      (.node 1994
                        (.node 1993
                          .leaf
                          .leaf)
                        (.node 1996
                          .leaf
                          .leaf))
                      (.node 2000
                        (.node 1998
                          .leaf
                          .leaf)
                        (.node 2001
                          .leaf
                          .leaf)))
                    (.node 2008
                      (.node 2005
                        (.node 2004
                          .leaf
                          .leaf)
                        (.node 2006
                          .leaf
                          .leaf))
                      (.node 2010
                        (.node 2009
                          .leaf
                          .leaf)
                        (.node 2012
                          .leaf
                          .leaf))))
                  (.node 2035
                    (.node 2023
                      (.node 2015
                        (.node 2014
                          .leaf
                          .leaf)
                        (.node 2019
                          .leaf
                          .leaf))
                      (.node 2027
                        (.node 2026
                          .leaf
                          .leaf)
                        (.node 2031
                          .leaf
                          .leaf)))
                    (.node 2047
                      (.node 2041
                        (.node 2039
                          .leaf
                          .leaf)
                        (.node 2043
                          .leaf
                          .leaf))
                      (.node 2055
                        (.node 2051
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 2112
                (.node 2091
                  (.node 2080
                    (.node 2071
                      (.node 2063
                        (.node 2059
                          .leaf
                          .leaf)
                        (.node 2067
                          .leaf
                          .leaf))
                      (.node 2075
                        (.node 2073
                          .leaf
                          .leaf)
                        (.node 2079
                          .leaf
                          .leaf)))
                    (.node 2086
                      (.node 2083
                        (.node 2082
                          .leaf
                          .leaf)
                        (.node 2084
                          .leaf
                          .leaf))
                      (.node 2088
                        (.node 2087
                          .leaf
                          .leaf)
                        (.node 2090
                          .leaf
                          .leaf))))
                  (.node 2102
                    (.node 2096
                      (.node 2094
                        (.node 2092
                          .leaf
                          .leaf)
                        (.node 2095
                          .leaf
                          .leaf))
                      (.node 2099
                        (.node 2098
                          .leaf
                          .leaf)
                        (.node 2100
                          .leaf
                          .leaf)))
                    (.node 2107
                      (.node 2104
                        (.node 2103
                          .leaf
                          .leaf)
                        (.node 2106
                          .leaf
                          .leaf))
                      (.node 2110
                        (.node 2108
                          .leaf
                          .leaf)
                        (.node 2111
                          .leaf
                          .leaf)))))
                (.node 2134
                  (.node 2123
                    (.node 2118
                      (.node 2115
                        (.node 2114
                          .leaf
                          .leaf)
                        (.node 2116
                          .leaf
                          .leaf))
                      (.node 2120
                        (.node 2119
                          .leaf
                          .leaf)
                        (.node 2122
                          .leaf
                          .leaf)))
                    (.node 2128
                      (.node 2126
                        (.node 2124
                          .leaf
                          .leaf)
                        (.node 2127
                          .leaf
                          .leaf))
                      (.node 2131
                        (.node 2130
                          .leaf
                          .leaf)
                        (.node 2132
                          .leaf
                          .leaf))))
                  (.node 2145
                    (.node 2139
                      (.node 2136
                        (.node 2135
                          .leaf
                          .leaf)
                        (.node 2138
                          .leaf
                          .leaf))
                      (.node 2143
                        (.node 2140
                          .leaf
                          .leaf)
                        (.node 2144
                          .leaf
                          .leaf)))
                    (.node 2151
                      (.node 2148
                        (.node 2147
                          .leaf
                          .leaf)
                        (.node 2149
                          .leaf
                          .leaf))
                      (.node 2153
                        (.node 2152
                          .leaf
                          .leaf)
                        .leaf)))))))))
      (.node 4584
        (.node 3845
          (.node 2360
            (.node 2240
              (.node 2197
                (.node 2176
                  (.node 2165
                    (.node 2160
                      (.node 2157
                        (.node 2156
                          .leaf
                          .leaf)
                        (.node 2159
                          .leaf
                          .leaf))
                      (.node 2163
                        (.node 2161
                          .leaf
                          .leaf)
                        (.node 2164
                          .leaf
                          .leaf)))
                    (.node 2171
                      (.node 2168
                        (.node 2167
                          .leaf
                          .leaf)
                        (.node 2169
                          .leaf
                          .leaf))
                      (.node 2173
                        (.node 2172
                          .leaf
                          .leaf)
                        (.node 2175
                          .leaf
                          .leaf))))
                  (.node 2187
                    (.node 2181
                      (.node 2179
                        (.node 2177
                          .leaf
                          .leaf)
                        (.node 2180
                          .leaf
                          .leaf))
                      (.node 2184
                        (.node 2183
                          .leaf
                          .leaf)
                        (.node 2185
                          .leaf
                          .leaf)))
                    (.node 2192
                      (.node 2189
                        (.node 2188
                          .leaf
                          .leaf)
                        (.node 2191
                          .leaf
                          .leaf))
                      (.node 2195
                        (.node 2193
                          .leaf
                          .leaf)
                        (.node 2196
                          .leaf
                          .leaf)))))
                (.node 2220
                  (.node 2209
                    (.node 2203
                      (.node 2200
                        (.node 2199
                          .leaf
                          .leaf)
                        (.node 2201
                          .leaf
                          .leaf))
                      (.node 2205
                        (.node 2204
                          .leaf
                          .leaf)
                        (.node 2208
                          .leaf
                          .leaf)))
                    (.node 2214
                      (.node 2212
                        (.node 2210
                          .leaf
                          .leaf)
                        (.node 2213
                          .leaf
                          .leaf))
                      (.node 2217
                        (.node 2216
                          .leaf
                          .leaf)
                        (.node 2218
                          .leaf
                          .leaf))))
                  (.node 2230
                    (.node 2225
                      (.node 2222
                        (.node 2221
                          .leaf
                          .leaf)
                        (.node 2224
                          .leaf
                          .leaf))
                      (.node 2228
                        (.node 2226
                          .leaf
                          .leaf)
                        (.node 2229
                          .leaf
                          .leaf)))
                    (.node 2236
                      (.node 2233
                        (.node 2232
                          .leaf
                          .leaf)
                        (.node 2234
                          .leaf
                          .leaf))
                      (.node 2238
                        (.node 2237
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 2299
                (.node 2262
                  (.node 2250
                    (.node 2245
                      (.node 2242
                        (.node 2241
                          .leaf
                          .leaf)
                        (.node 2244
                          .leaf
                          .leaf))
                      (.node 2248
                        (.node 2246
                          .leaf
                          .leaf)
                        (.node 2249
                          .leaf
                          .leaf)))
                    (.node 2257
                      (.node 2253
                        (.node 2252
                          .leaf
                          .leaf)
                        (.node 2254
                          .leaf
                          .leaf))
                      (.node 2260
                        (.node 2258
                          .leaf
                          .leaf)
                        (.node 2261
                          .leaf
                          .leaf))))
                  (.node 2273
                    (.node 2268
                      (.node 2265
                        (.node 2264
                          .leaf
                          .leaf)
                        (.node 2266
                          .leaf
                          .leaf))
                      (.node 2270
                        (.node 2269
                          .leaf
                          .leaf)
                        (.node 2272
                          .leaf
                          .leaf)))
                    (.node 2283
                      (.node 2275
                        (.node 2274
                          .leaf
                          .leaf)
                        (.node 2279
                          .leaf
                          .leaf))
                      (.node 2291
                        (.node 2287
                          .leaf
                          .leaf)
                        (.node 2295
                          .leaf
                          .leaf)))))
                (.node 2345
                  (.node 2331
                    (.node 2315
                      (.node 2307
                        (.node 2303
                          .leaf
                          .leaf)
                        (.node 2311
                          .leaf
                          .leaf))
                      (.node 2323
                        (.node 2319
                          .leaf
                          .leaf)
                        (.node 2327
                          .leaf
                          .leaf)))
                    (.node 2341
                      (.node 2339
                        (.node 2335
                          .leaf
                          .leaf)
                        (.node 2340
                          .leaf
                          .leaf))
                      (.node 2343
                        (.node 2342
                          .leaf
                          .leaf)
                        (.node 2344
                          .leaf
                          .leaf))))
                  (.node 2353
                    (.node 2349
                      (.node 2347
                        (.node 2346
                          .leaf
                          .leaf)
                        (.node 2348
                          .leaf
                          .leaf))
                      (.node 2351
                        (.node 2350
                          .leaf
                          .leaf)
                        (.node 2352
                          .leaf
                          .leaf)))
                    (.node 2357
                      (.node 2355
                        (.node 2354
                          .leaf
                          .leaf)
                        (.node 2356
                          .leaf
                          .leaf))
                      (.node 2359
                        (.node 2358
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 2874
              (.node 2392
                (.node 2376
                  (.node 2368
                    (.node 2364
                      (.node 2362
                        (.node 2361
                          .leaf
                          .leaf)
                        (.node 2363
                          .leaf
                          .leaf))
                      (.node 2366
                        (.node 2365
                          .leaf
                          .leaf)
                        (.node 2367
                          .leaf
                          .leaf)))
                    (.node 2372
                      (.node 2370
                        (.node 2369
                          .leaf
                          .leaf)
                        (.node 2371
                          .leaf
                          .leaf))
                      (.node 2374
                        (.node 2373
                          .leaf
                          .leaf)
                        (.node 2375
                          .leaf
                          .leaf))))
                  (.node 2384
                    (.node 2380
                      (.node 2378
                        (.node 2377
                          .leaf
                          .leaf)
                        (.node 2379
                          .leaf
                          .leaf))
                      (.node 2382
                        (.node 2381
                          .leaf
                          .leaf)
                        (.node 2383
                          .leaf
                          .leaf)))
                    (.node 2388
                      (.node 2386
                        (.node 2385
                          .leaf
                          .leaf)
                        (.node 2387
                          .leaf
                          .leaf))
                      (.node 2390
                        (.node 2389
                          .leaf
                          .leaf)
                        (.node 2391
                          .leaf
                          .leaf)))))
                (.node 2483
                  (.node 2400
                    (.node 2396
                      (.node 2394
                        (.node 2393
                          .leaf
                          .leaf)
                        (.node 2395
                          .leaf
                          .leaf))
                      (.node 2398
                        (.node 2397
                          .leaf
                          .leaf)
                        (.node 2399
                          .leaf
                          .leaf)))
                    (.node 2404
                      (.node 2402
                        (.node 2401
                          .leaf
                          .leaf)
                        (.node 2403
                          .leaf
                          .leaf))
                      (.node 2406
                        (.node 2405
                          .leaf
                          .leaf)
                        (.node 2443
                          .leaf
                          .leaf))))
                  (.node 2763
                    (.node 2603
                      (.node 2524
                        (.node 2523
                          .leaf
                          .leaf)
                        (.node 2566
                          .leaf
                          .leaf))
                      (.node 2605
                        (.node 2604
                          .leaf
                          .leaf)
                        (.node 2606
                          .leaf
                          .leaf)))
                    (.node 2844
                      (.node 2806
                        (.node 2765
                          .leaf
                          .leaf)
                        (.node 2843
                          .leaf
                          .leaf))
                      (.node 2846
                        (.node 2845
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 3434
                (.node 3048
                  (.node 2954
                    (.node 2883
                      (.node 2876
                        (.node 2875
                          .leaf
                          .leaf)
                        (.node 2882
                          .leaf
                          .leaf))
                      (.node 2886
                        (.node 2885
                          .leaf
                          .leaf)
                        (.node 2926
                          .leaf
                          .leaf)))
                    (.node 3003
                      (.node 2956
                        (.node 2955
                          .leaf
                          .leaf)
                        (.node 2966
                          .leaf
                          .leaf))
                      (.node 3006
                        (.node 3005
                          .leaf
                          .leaf)
                        (.node 3047
                          .leaf
                          .leaf))))
                  (.node 3056
                    (.node 3052
                      (.node 3050
                        (.node 3049
                          .leaf
                          .leaf)
                        (.node 3051
                          .leaf
                          .leaf))
                      (.node 3054
                        (.node 3053
                          .leaf
                          .leaf)
                        (.node 3055
                          .leaf
                          .leaf)))
                    (.node 3277
                      (.node 3158
                        (.node 3157
                          .leaf
                          .leaf)
                        (.node 3231
                          .leaf
                          .leaf))
                      (.node 3387
                        (.node 3357
                          .leaf
                          .leaf)
                        (.node 3429
                          .leaf
                          .leaf)))))
                (.node 3788
                  (.node 3637
                    (.node 3514
                      (.node 3480
                        (.node 3436
                          .leaf
                          .leaf)
                        (.node 3511
                          .leaf
                          .leaf))
                      (.node 3601
                        (.node 3594
                          .leaf
                          .leaf)
                        (.node 3606
                          .leaf
                          .leaf)))
                    (.node 3784
                      (.node 3703
                        (.node 3687
                          .leaf
                          .leaf)
                        (.node 3783
                          .leaf
                          .leaf))
                      (.node 3786
                        (.node 3785
                          .leaf
                          .leaf)
                        (.node 3787
                          .leaf
                          .leaf))))
                  (.node 3796
                    (.node 3792
                      (.node 3790
                        (.node 3789
                          .leaf
                          .leaf)
                        (.node 3791
                          .leaf
                          .leaf))
                      (.node 3794
                        (.node 3793
                          .leaf
                          .leaf)
                        (.node 3795
                          .leaf
                          .leaf)))
                    (.node 3837
                      (.node 3798
                        (.node 3797
                          .leaf
                          .leaf)
                        (.node 3836
                          .leaf
                          .leaf))
                      (.node 3843
                        (.node 3839
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 4188
            (.node 4018
              (.node 3960
                (.node 3869
                  (.node 3860
                    (.node 3855
                      (.node 3853
                        (.node 3852
                          .leaf
                          .leaf)
                        (.node 3854
                          .leaf
                          .leaf))
                      (.node 3858
                        (.node 3856
                          .leaf
                          .leaf)
                        (.node 3859
                          .leaf
                          .leaf)))
                    (.node 3864
                      (.node 3862
                        (.node 3861
                          .leaf
                          .leaf)
                        (.node 3863
                          .leaf
                          .leaf))
                      (.node 3867
                        (.node 3866
                          .leaf
                          .leaf)
                        (.node 3868
                          .leaf
                          .leaf))))
                  (.node 3915
                    (.node 3877
                      (.node 3875
                        (.node 3870
                          .leaf
                          .leaf)
                        (.node 3876
                          .leaf
                          .leaf))
                      (.node 3879
                        (.node 3878
                          .leaf
                          .leaf)
                        (.node 3892
                          .leaf
                          .leaf)))
                    (.node 3952
                      (.node 3919
                        (.node 3917
                          .leaf
                          .leaf)
                        (.node 3935
                          .leaf
                          .leaf))
                      (.node 3956
                        (.node 3954
                          .leaf
                          .leaf)
                        (.node 3958
                          .leaf
                          .leaf)))))
                (.node 3992
                  (.node 3976
                    (.node 3968
                      (.node 3964
                        (.node 3962
                          .leaf
                          .leaf)
                        (.node 3966
                          .leaf
                          .leaf))
                      (.node 3972
                        (.node 3970
                          .leaf
                          .leaf)
                        (.node 3974
                          .leaf
                          .leaf)))
                    (.node 3984
                      (.node 3980
                        (.node 3978
                          .leaf
                          .leaf)
                        (.node 3982
                          .leaf
                          .leaf))
                      (.node 3988
                        (.node 3986
                          .leaf
                          .leaf)
                        (.node 3990
                          .leaf
                          .leaf))))
                  (.node 4008
                    (.node 4000
                      (.node 3996
                        (.node 3994
                          .leaf
                          .leaf)
                        (.node 3998
                          .leaf
                          .leaf))
                      (.node 4004
                        (.node 4002
                          .leaf
                          .leaf)
                        (.node 4006
                          .leaf
                          .leaf)))
                    (.node 4015
                      (.node 4012
                        (.node 4010
                          .leaf
                          .leaf)
                        (.node 4014
                          .leaf
                          .leaf))
                      (.node 4017
                        (.node 4016
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 4057
                (.node 4038
                  (.node 4026
                    (.node 4022
                      (.node 4020
                        (.node 4019
                          .leaf
                          .leaf)
                        (.node 4021
                          .leaf
                          .leaf))
                      (.node 4024
                        (.node 4023
                          .leaf
                          .leaf)
                        (.node 4025
                          .leaf
                          .leaf)))
                    (.node 4030
                      (.node 4028
                        (.node 4027
                          .leaf
                          .leaf)
                        (.node 4029
                          .leaf
                          .leaf))
                      (.node 4036
                        (.node 4035
                          .leaf
                          .leaf)
                        (.node 4037
                          .leaf
                          .leaf))))
                  (.node 4049
                    (.node 4042
                      (.node 4040
                        (.node 4039
                          .leaf
                          .leaf)
                        (.node 4041
                          .leaf
                          .leaf))
                      (.node 4045
                        (.node 4043
                          .leaf
                          .leaf)
                        (.node 4047
                          .leaf
                          .leaf)))
                    (.node 4053
                      (.node 4051
                        (.node 4050
                          .leaf
                          .leaf)
                        (.node 4052
                          .leaf
                          .leaf))
                      (.node 4055
                        (.node 4054
                          .leaf
                          .leaf)
                        (.node 4056
                          .leaf
                          .leaf)))))
                (.node 4124
                  (.node 4082
                    (.node 4066
                      (.node 4061
                        (.node 4058
                          .leaf
                          .leaf)
                        (.node 4065
                          .leaf
                          .leaf))
                      (.node 4078
                        (.node 4076
                          .leaf
                          .leaf)
                        (.node 4080
                          .leaf
                          .leaf)))
                    (.node 4098
                      (.node 4094
                        (.node 4092
                          .leaf
                          .leaf)
                        (.node 4096
                          .leaf
                          .leaf))
                      (.node 4110
                        (.node 4108
                          .leaf
                          .leaf)
                        (.node 4112
                          .leaf
                          .leaf))))
                  (.node 4148
                    (.node 4139
                      (.node 4128
                        (.node 4126
                          .leaf
                          .leaf)
                        (.node 4138
                          .leaf
                          .leaf))
                      (.node 4146
                        (.node 4140
                          .leaf
                          .leaf)
                        (.node 4147
                          .leaf
                          .leaf)))
                    (.node 4167
                      (.node 4150
                        (.node 4149
                          .leaf
                          .leaf)
                        (.node 4151
                          .leaf
                          .leaf))
                      (.node 4186
                        (.node 4184
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 4379
              (.node 4269
                (.node 4248
                  (.node 4204
                    (.node 4196
                      (.node 4192
                        (.node 4190
                          .leaf
                          .leaf)
                        (.node 4194
                          .leaf
                          .leaf))
                      (.node 4200
                        (.node 4198
                          .leaf
                          .leaf)
                        (.node 4202
                          .leaf
                          .leaf)))
                    (.node 4212
                      (.node 4208
                        (.node 4206
                          .leaf
                          .leaf)
                        (.node 4210
                          .leaf
                          .leaf))
                      (.node 4236
                        (.node 4214
                          .leaf
                          .leaf)
                        (.node 4247
                          .leaf
                          .leaf))))
                  (.node 4256
                    (.node 4252
                      (.node 4250
                        (.node 4249
                          .leaf
                          .leaf)
                        (.node 4251
                          .leaf
                          .leaf))
                      (.node 4254
                        (.node 4253
                          .leaf
                          .leaf)
                        (.node 4255
                          .leaf
                          .leaf)))
                    (.node 4260
                      (.node 4258
                        (.node 4257
                          .leaf
                          .leaf)
                        (.node 4259
                          .leaf
                          .leaf))
                      (.node 4262
                        (.node 4261
                          .leaf
                          .leaf)
                        (.node 4268
                          .leaf
                          .leaf)))))
                (.node 4324
                  (.node 4282
                    (.node 4274
                      (.node 4272
                        (.node 4270
                          .leaf
                          .leaf)
                        (.node 4273
                          .leaf
                          .leaf))
                      (.node 4278
                        (.node 4277
                          .leaf
                          .leaf)
                        (.node 4281
                          .leaf
                          .leaf)))
                    (.node 4312
                      (.node 4308
                        (.node 4300
                          .leaf
                          .leaf)
                        (.node 4310
                          .leaf
                          .leaf))
                      (.node 4316
                        (.node 4314
                          .leaf
                          .leaf)
                        (.node 4320
                          .leaf
                          .leaf))))
                  (.node 4348
                    (.node 4332
                      (.node 4328
                        (.node 4326
                          .leaf
                          .leaf)
                        (.node 4330
                          .leaf
                          .leaf))
                      (.node 4342
                        (.node 4340
                          .leaf
                          .leaf)
                        (.node 4346
                          .leaf
                          .leaf)))
                    (.node 4370
                      (.node 4358
                        (.node 4356
                          .leaf
                          .leaf)
                        (.node 4360
                          .leaf
                          .leaf))
                      (.node 4372
                        (.node 4371
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 4483
                (.node 4440
                  (.node 4420
                    (.node 4383
                      (.node 4381
                        (.node 4380
                          .leaf
                          .leaf)
                        (.node 4382
                          .leaf
                          .leaf))
                      (.node 4416
                        (.node 4399
                          .leaf
                          .leaf)
                        (.node 4418
                          .leaf
                          .leaf)))
                    (.node 4428
                      (.node 4424
                        (.node 4422
                          .leaf
                          .leaf)
                        (.node 4426
                          .leaf
                          .leaf))
                      (.node 4432
                        (.node 4430
                          .leaf
                          .leaf)
                        (.node 4436
                          .leaf
                          .leaf))))
                  (.node 4472
                    (.node 4464
                      (.node 4448
                        (.node 4444
                          .leaf
                          .leaf)
                        (.node 4456
                          .leaf
                          .leaf))
                      (.node 4468
                        (.node 4466
                          .leaf
                          .leaf)
                        (.node 4470
                          .leaf
                          .leaf)))
                    (.node 4479
                      (.node 4476
                        (.node 4474
                          .leaf
                          .leaf)
                        (.node 4478
                          .leaf
                          .leaf))
                      (.node 4481
                        (.node 4480
                          .leaf
                          .leaf)
                        (.node 4482
                          .leaf
                          .leaf)))))
                (.node 4509
                  (.node 4491
                    (.node 4487
                      (.node 4485
                        (.node 4484
                          .leaf
                          .leaf)
                        (.node 4486
                          .leaf
                          .leaf))
                      (.node 4489
                        (.node 4488
                          .leaf
                          .leaf)
                        (.node 4490
                          .leaf
                          .leaf)))
                    (.node 4501
                      (.node 4493
                        (.node 4492
                          .leaf
                          .leaf)
                        (.node 4494
                          .leaf
                          .leaf))
                      (.node 4505
                        (.node 4502
                          .leaf
                          .leaf)
                        (.node 4506
                          .leaf
                          .leaf))))
                  (.node 4562
                    (.node 4540
                      (.node 4514
                        (.node 4513
                          .leaf
                          .leaf)
                        (.node 4536
                          .leaf
                          .leaf))
                      (.node 4556
                        (.node 4544
                          .leaf
                          .leaf)
                        (.node 4558
                          .leaf
                          .leaf)))
                    (.node 4576
                      (.node 4572
                        (.node 4564
                          .leaf
                          .leaf)
                        (.node 4574
                          .leaf
                          .leaf))
                      (.node 4580
                        (.node 4578
                          .leaf
                          .leaf)
                        .leaf))))))))
        (.node 5748
          (.node 5066
            (.node 4776
              (.node 4688
                (.node 4656
                  (.node 4613
                    (.node 4594
                      (.node 4590
                        (.node 4588
                          .leaf
                          .leaf)
                        (.node 4592
                          .leaf
                          .leaf))
                      (.node 4603
                        (.node 4602
                          .leaf
                          .leaf)
                        (.node 4604
                          .leaf
                          .leaf)))
                    (.node 4648
                      (.node 4615
                        (.node 4614
                          .leaf
                          .leaf)
                        (.node 4631
                          .leaf
                          .leaf))
                      (.node 4652
                        (.node 4650
                          .leaf
                          .leaf)
                        (.node 4654
                          .leaf
                          .leaf))))
                  (.node 4672
                    (.node 4664
                      (.node 4660
                        (.node 4658
                          .leaf
                          .leaf)
                        (.node 4662
                          .leaf
                          .leaf))
                      (.node 4668
                        (.node 4666
                          .leaf
                          .leaf)
                        (.node 4670
                          .leaf
                          .leaf)))
                    (.node 4680
                      (.node 4676
                        (.node 4674
                          .leaf
                          .leaf)
                        (.node 4678
                          .leaf
                          .leaf))
                      (.node 4684
                        (.node 4682
                          .leaf
                          .leaf)
                        (.node 4686
                          .leaf
                          .leaf)))))
                (.node 4715
                  (.node 4704
                    (.node 4696
                      (.node 4692
                        (.node 4690
                          .leaf
                          .leaf)
                        (.node 4694
                          .leaf
                          .leaf))
                      (.node 4700
                        (.node 4698
                          .leaf
                          .leaf)
                        (.node 4702
                          .leaf
                          .leaf)))
                    (.node 4711
                      (.node 4708
                        (.node 4706
                          .leaf
                          .leaf)
                        (.node 4710
                          .leaf
                          .leaf))
                      (.node 4713
                        (.node 4712
                          .leaf
                          .leaf)
                        (.node 4714
                          .leaf
                          .leaf))))
                  (.node 4723
                    (.node 4719
                      (.node 4717
                        (.node 4716
                          .leaf
                          .leaf)
                        (.node 4718
                          .leaf
                          .leaf))
                      (.node 4721
                        (.node 4720
                          .leaf
                          .leaf)
                        (.node 4722
                          .leaf
                          .leaf)))
                    (.node 4764
                      (.node 4725
                        (.node 4724
                          .leaf
                          .leaf)
                        (.node 4726
                          .leaf
                          .leaf))
                      (.node 4772
                        (.node 4768
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 4999
                (.node 4895
                  (.node 4808
                    (.node 4796
                      (.node 4782
                        (.node 4780
                          .leaf
                          .leaf)
                        (.node 4784
                          .leaf
                          .leaf))
                      (.node 4802
                        (.node 4800
                          .leaf
                          .leaf)
                        (.node 4804
                          .leaf
                          .leaf)))
                    (.node 4843
                      (.node 4816
                        (.node 4814
                          .leaf
                          .leaf)
                        (.node 4824
                          .leaf
                          .leaf))
                      (.node 4847
                        (.node 4846
                          .leaf
                          .leaf)
                        (.node 4855
                          .leaf
                          .leaf))))
                  (.node 4980
                    (.node 4976
                      (.node 4974
                        (.node 4973
                          .leaf
                          .leaf)
                        (.node 4975
                          .leaf
                          .leaf))
                      (.node 4978
                        (.node 4977
                          .leaf
                          .leaf)
                        (.node 4979
                          .leaf
                          .leaf)))
                    (.node 4993
                      (.node 4990
                        (.node 4989
                          .leaf
                          .leaf)
                        (.node 4991
                          .leaf
                          .leaf))
                      (.node 4997
                        (.node 4994
                          .leaf
                          .leaf)
                        (.node 4998
                          .leaf
                          .leaf)))))
                (.node 5019
                  (.node 5009
                    (.node 5004
                      (.node 5002
                        (.node 5001
                          .leaf
                          .leaf)
                        (.node 5003
                          .leaf
                          .leaf))
                      (.node 5006
                        (.node 5005
                          .leaf
                          .leaf)
                        (.node 5007
                          .leaf
                          .leaf)))
                    (.node 5014
                      (.node 5011
                        (.node 5010
                          .leaf
                          .leaf)
                        (.node 5012
                          .leaf
                          .leaf))
                      (.node 5017
                        (.node 5015
                          .leaf
                          .leaf)
                        (.node 5018
                          .leaf
                          .leaf))))
                  (.node 5035
                    (.node 5031
                      (.node 5022
                        (.node 5020
                          .leaf
                          .leaf)
                        (.node 5030
                          .leaf
                          .leaf))
                      (.node 5033
                        (.node 5032
                          .leaf
                          .leaf)
                        (.node 5034
                          .leaf
                          .leaf)))
                    (.node 5061
                      (.node 5057
                        (.node 5052
                          .leaf
                          .leaf)
                        (.node 5060
                          .leaf
                          .leaf))
                      (.node 5065
                        (.node 5064
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 5333
              (.node 5251
                (.node 5107
                  (.node 5081
                    (.node 5072
                      (.node 5068
                        (.node 5067
                          .leaf
                          .leaf)
                        (.node 5069
                          .leaf
                          .leaf))
                      (.node 5074
                        (.node 5073
                          .leaf
                          .leaf)
                        (.node 5080
                          .leaf
                          .leaf)))
                    (.node 5096
                      (.node 5093
                        (.node 5082
                          .leaf
                          .leaf)
                        (.node 5094
                          .leaf
                          .leaf))
                      (.node 5098
                        (.node 5097
                          .leaf
                          .leaf)
                        (.node 5099
                          .leaf
                          .leaf))))
                  (.node 5231
                    (.node 5227
                      (.node 5225
                        (.node 5147
                          .leaf
                          .leaf)
                        (.node 5226
                          .leaf
                          .leaf))
                      (.node 5229
                        (.node 5228
                          .leaf
                          .leaf)
                        (.node 5230
                          .leaf
                          .leaf)))
                    (.node 5243
                      (.node 5241
                        (.node 5232
                          .leaf
                          .leaf)
                        (.node 5242
                          .leaf
                          .leaf))
                      (.node 5249
                        (.node 5245
                          .leaf
                          .leaf)
                        (.node 5250
                          .leaf
                          .leaf)))))
                (.node 5282
                  (.node 5263
                    (.node 5256
                      (.node 5254
                        (.node 5253
                          .leaf
                          .leaf)
                        (.node 5255
                          .leaf
                          .leaf))
                      (.node 5261
                        (.node 5258
                          .leaf
                          .leaf)
                        (.node 5262
                          .leaf
                          .leaf)))
                    (.node 5270
                      (.node 5266
                        (.node 5264
                          .leaf
                          .leaf)
                        (.node 5269
                          .leaf
                          .leaf))
                      (.node 5272
                        (.node 5271
                          .leaf
                          .leaf)
                        (.node 5274
                          .leaf
                          .leaf))))
                  (.node 5317
                    (.node 5308
                      (.node 5284
                        (.node 5283
                          .leaf
                          .leaf)
                        (.node 5304
                          .leaf
                          .leaf))
                      (.node 5312
                        (.node 5309
                          .leaf
                          .leaf)
                        (.node 5316
                          .leaf
                          .leaf)))
                    (.node 5325
                      (.node 5320
                        (.node 5319
                          .leaf
                          .leaf)
                        (.node 5324
                          .leaf
                          .leaf))
                      (.node 5332
                        (.node 5328
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 5522
                (.node 5502
                  (.node 5359
                    (.node 5348
                      (.node 5345
                        (.node 5334
                          .leaf
                          .leaf)
                        (.node 5347
                          .leaf
                          .leaf))
                      (.node 5350
                        (.node 5349
                          .leaf
                          .leaf)
                        (.node 5351
                          .leaf
                          .leaf)))
                    (.node 5495
                      (.node 5493
                        (.node 5399
                          .leaf
                          .leaf)
                        (.node 5494
                          .leaf
                          .leaf))
                      (.node 5499
                        (.node 5497
                          .leaf
                          .leaf)
                        (.node 5501
                          .leaf
                          .leaf))))
                  (.node 5511
                    (.node 5506
                      (.node 5504
                        (.node 5503
                          .leaf
                          .leaf)
                        (.node 5505
                          .leaf
                          .leaf))
                      (.node 5508
                        (.node 5507
                          .leaf
                          .leaf)
                        (.node 5509
                          .leaf
                          .leaf)))
                    (.node 5516
                      (.node 5514
                        (.node 5513
                          .leaf
                          .leaf)
                        (.node 5515
                          .leaf
                          .leaf))
                      (.node 5519
                        (.node 5517
                          .leaf
                          .leaf)
                        (.node 5521
                          .leaf
                          .leaf)))))
                (.node 5578
                  (.node 5539
                    (.node 5535
                      (.node 5524
                        (.node 5523
                          .leaf
                          .leaf)
                        (.node 5534
                          .leaf
                          .leaf))
                      (.node 5537
                        (.node 5536
                          .leaf
                          .leaf)
                        (.node 5538
                          .leaf
                          .leaf)))
                    (.node 5571
                      (.node 5568
                        (.node 5562
                          .leaf
                          .leaf)
                        (.node 5569
                          .leaf
                          .leaf))
                      (.node 5576
                        (.node 5572
                          .leaf
                          .leaf)
                        (.node 5577
                          .leaf
                          .leaf))))
                  (.node 5602
                    (.node 5586
                      (.node 5584
                        (.node 5580
                          .leaf
                          .leaf)
                        (.node 5585
                          .leaf
                          .leaf))
                      (.node 5600
                        (.node 5598
                          .leaf
                          .leaf)
                        (.node 5601
                          .leaf
                          .leaf)))
                    (.node 5745
                      (.node 5611
                        (.node 5603
                          .leaf
                          .leaf)
                        (.node 5651
                          .leaf
                          .leaf))
                      (.node 5747
                        (.node 5746
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 6232
            (.node 5959
              (.node 5821
                (.node 5770
                  (.node 5757
                    (.node 5753
                      (.node 5750
                        (.node 5749
                          .leaf
                          .leaf)
                        (.node 5752
                          .leaf
                          .leaf))
                      (.node 5755
                        (.node 5754
                          .leaf
                          .leaf)
                        (.node 5756
                          .leaf
                          .leaf)))
                    (.node 5762
                      (.node 5759
                        (.node 5758
                          .leaf
                          .leaf)
                        (.node 5760
                          .leaf
                          .leaf))
                      (.node 5764
                        (.node 5763
                          .leaf
                          .leaf)
                        (.node 5767
                          .leaf
                          .leaf))))
                  (.node 5791
                    (.node 5787
                      (.node 5772
                        (.node 5771
                          .leaf
                          .leaf)
                        (.node 5786
                          .leaf
                          .leaf))
                      (.node 5789
                        (.node 5788
                          .leaf
                          .leaf)
                        (.node 5790
                          .leaf
                          .leaf)))
                    (.node 5817
                      (.node 5814
                        (.node 5808
                          .leaf
                          .leaf)
                        (.node 5816
                          .leaf
                          .leaf))
                      (.node 5819
                        (.node 5818
                          .leaf
                          .leaf)
                        (.node 5820
                          .leaf
                          .leaf)))))
                (.node 5919
                  (.node 5838
                    (.node 5827
                      (.node 5825
                        (.node 5824
                          .leaf
                          .leaf)
                        (.node 5826
                          .leaf
                          .leaf))
                      (.node 5833
                        (.node 5830
                          .leaf
                          .leaf)
                        (.node 5834
                          .leaf
                          .leaf)))
                    (.node 5853
                      (.node 5850
                        (.node 5849
                          .leaf
                          .leaf)
                        (.node 5852
                          .leaf
                          .leaf))
                      (.node 5863
                        (.node 5855
                          .leaf
                          .leaf)
                        (.node 5903
                          .leaf
                          .leaf))))
                  (.node 5935
                    (.node 5927
                      (.node 5923
                        (.node 5921
                          .leaf
                          .leaf)
                        (.node 5925
                          .leaf
                          .leaf))
                      (.node 5931
                        (.node 5929
                          .leaf
                          .leaf)
                        (.node 5933
                          .leaf
                          .leaf)))
                    (.node 5947
                      (.node 5941
                        (.node 5939
                          .leaf
                          .leaf)
                        (.node 5943
                          .leaf
                          .leaf))
                      (.node 5955
                        (.node 5951
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 6031
                (.node 5985
                  (.node 5977
                    (.node 5969
                      (.node 5965
                        (.node 5963
                          .leaf
                          .leaf)
                        (.node 5968
                          .leaf
                          .leaf))
                      (.node 5972
                        (.node 5970
                          .leaf
                          .leaf)
                        (.node 5975
                          .leaf
                          .leaf)))
                    (.node 5981
                      (.node 5979
                        (.node 5978
                          .leaf
                          .leaf)
                        (.node 5980
                          .leaf
                          .leaf))
                      (.node 5983
                        (.node 5982
                          .leaf
                          .leaf)
                        (.node 5984
                          .leaf
                          .leaf))))
                  (.node 6010
                    (.node 5998
                      (.node 5987
                        (.node 5986
                          .leaf
                          .leaf)
                        (.node 5988
                          .leaf
                          .leaf))
                      (.node 6004
                        (.node 6002
                          .leaf
                          .leaf)
                        (.node 6006
                          .leaf
                          .leaf)))
                    (.node 6020
                      (.node 6014
                        (.node 6012
                          .leaf
                          .leaf)
                        (.node 6018
                          .leaf
                          .leaf))
                      (.node 6026
                        (.node 6022
                          .leaf
                          .leaf)
                        (.node 6028
                          .leaf
                          .leaf)))))
                (.node 6106
                  (.node 6043
                    (.node 6039
                      (.node 6033
                        (.node 6032
                          .leaf
                          .leaf)
                        (.node 6038
                          .leaf
                          .leaf))
                      (.node 6041
                        (.node 6040
                          .leaf
                          .leaf)
                        (.node 6042
                          .leaf
                          .leaf)))
                    (.node 6089
                      (.node 6073
                        (.node 6065
                          .leaf
                          .leaf)
                        (.node 6081
                          .leaf
                          .leaf))
                      (.node 6104
                        (.node 6101
                          .leaf
                          .leaf)
                        (.node 6105
                          .leaf
                          .leaf))))
                  (.node 6209
                    (.node 6193
                      (.node 6115
                        (.node 6107
                          .leaf
                          .leaf)
                        (.node 6155
                          .leaf
                          .leaf))
                      (.node 6203
                        (.node 6199
                          .leaf
                          .leaf)
                        (.node 6207
                          .leaf
                          .leaf)))
                    (.node 6228
                      (.node 6215
                        (.node 6211
                          .leaf
                          .leaf)
                        (.node 6217
                          .leaf
                          .leaf))
                      (.node 6231
                        (.node 6230
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 6512
              (.node 6357
                (.node 6272
                  (.node 6240
                    (.node 6236
                      (.node 6234
                        (.node 6233
                          .leaf
                          .leaf)
                        (.node 6235
                          .leaf
                          .leaf))
                      (.node 6238
                        (.node 6237
                          .leaf
                          .leaf)
                        (.node 6239
                          .leaf
                          .leaf)))
                    (.node 6260
                      (.node 6256
                        (.node 6250
                          .leaf
                          .leaf)
                        (.node 6258
                          .leaf
                          .leaf))
                      (.node 6264
                        (.node 6262
                          .leaf
                          .leaf)
                        (.node 6270
                          .leaf
                          .leaf))))
                  (.node 6293
                    (.node 6284
                      (.node 6280
                        (.node 6278
                          .leaf
                          .leaf)
                        (.node 6283
                          .leaf
                          .leaf))
                      (.node 6290
                        (.node 6285
                          .leaf
                          .leaf)
                        (.node 6292
                          .leaf
                          .leaf)))
                    (.node 6327
                      (.node 6295
                        (.node 6294
                          .leaf
                          .leaf)
                        (.node 6325
                          .leaf
                          .leaf))
                      (.node 6341
                        (.node 6333
                          .leaf
                          .leaf)
                        (.node 6356
                          .leaf
                          .leaf)))))
                (.node 6457
                  (.node 6429
                    (.node 6407
                      (.node 6359
                        (.node 6358
                          .leaf
                          .leaf)
                        (.node 6367
                          .leaf
                          .leaf))
                      (.node 6425
                        (.node 6423
                          .leaf
                          .leaf)
                        (.node 6427
                          .leaf
                          .leaf)))
                    (.node 6449
                      (.node 6445
                        (.node 6439
                          .leaf
                          .leaf)
                        (.node 6447
                          .leaf
                          .leaf))
                      (.node 6453
                        (.node 6451
                          .leaf
                          .leaf)
                        (.node 6455
                          .leaf
                          .leaf))))
                  (.node 6479
                    (.node 6465
                      (.node 6461
                        (.node 6459
                          .leaf
                          .leaf)
                        (.node 6463
                          .leaf
                          .leaf))
                      (.node 6469
                        (.node 6467
                          .leaf
                          .leaf)
                        (.node 6471
                          .leaf
                          .leaf)))
                    (.node 6483
                      (.node 6481
                        (.node 6480
                          .leaf
                          .leaf)
                        (.node 6482
                          .leaf
                          .leaf))
                      (.node 6510
                        (.node 6502
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 6715
                (.node 6589
                  (.node 6567
                    (.node 6528
                      (.node 6520
                        (.node 6518
                          .leaf
                          .leaf)
                        (.node 6526
                          .leaf
                          .leaf))
                      (.node 6543
                        (.node 6542
                          .leaf
                          .leaf)
                        (.node 6544
                          .leaf
                          .leaf)))
                    (.node 6579
                      (.node 6575
                        (.node 6573
                          .leaf
                          .leaf)
                        (.node 6577
                          .leaf
                          .leaf))
                      (.node 6583
                        (.node 6581
                          .leaf
                          .leaf)
                        (.node 6585
                          .leaf
                          .leaf))))
                  (.node 6611
                    (.node 6606
                      (.node 6593
                        (.node 6591
                          .leaf
                          .leaf)
                        (.node 6605
                          .leaf
                          .leaf))
                      (.node 6609
                        (.node 6608
                          .leaf
                          .leaf)
                        (.node 6610
                          .leaf
                          .leaf)))
                    (.node 6705
                      (.node 6659
                        (.node 6619
                          .leaf
                          .leaf)
                        (.node 6703
                          .leaf
                          .leaf))
                      (.node 6711
                        (.node 6707
                          .leaf
                          .leaf)
                        (.node 6713
                          .leaf
                          .leaf)))))
                (.node 6770
                  (.node 6743
                    (.node 6735
                      (.node 6721
                        (.node 6719
                          .leaf
                          .leaf)
                        (.node 6734
                          .leaf
                          .leaf))
                      (.node 6739
                        (.node 6736
                          .leaf
                          .leaf)
                        (.node 6740
                          .leaf
                          .leaf)))
                    (.node 6760
                      (.node 6754
                        (.node 6744
                          .leaf
                          .leaf)
                        (.node 6758
                          .leaf
                          .leaf))
                      (.node 6766
                        (.node 6762
                          .leaf
                          .leaf)
                        (.node 6768
                          .leaf
                          .leaf))))
                  (.node 6796
                    (.node 6782
                      (.node 6776
                        (.node 6774
                          .leaf
                          .leaf)
                        (.node 6778
                          .leaf
                          .leaf))
                      (.node 6794
                        (.node 6784
                          .leaf
                          .leaf)
                        (.node 6795
                          .leaf
                          .leaf)))
                    (.node 6821
                      (.node 6798
                        (.node 6797
                          .leaf
                          .leaf)
                        (.node 6799
                          .leaf
                          .leaf))
                      (.node 6845
                        (.node 6837
                          .leaf
                          .leaf)
                        .leaf))))))))))
    (.node 15947
      (.node 9903
        (.node 8461
          (.node 7565
            (.node 7113
              (.node 6983
                (.node 6941
                  (.node 6931
                    (.node 6911
                      (.node 6863
                        (.node 6862
                          .leaf
                          .leaf)
                        (.node 6871
                          .leaf
                          .leaf))
                      (.node 6928
                        (.node 6927
                          .leaf
                          .leaf)
                        (.node 6929
                          .leaf
                          .leaf)))
                    (.node 6936
                      (.node 6933
                        (.node 6932
                          .leaf
                          .leaf)
                        (.node 6935
                          .leaf
                          .leaf))
                      (.node 6939
                        (.node 6937
                          .leaf
                          .leaf)
                        (.node 6940
                          .leaf
                          .leaf))))
                  (.node 6963
                    (.node 6955
                      (.node 6951
                        (.node 6943
                          .leaf
                          .leaf)
                        (.node 6953
                          .leaf
                          .leaf))
                      (.node 6959
                        (.node 6957
                          .leaf
                          .leaf)
                        (.node 6961
                          .leaf
                          .leaf)))
                    (.node 6971
                      (.node 6967
                        (.node 6965
                          .leaf
                          .leaf)
                        (.node 6969
                          .leaf
                          .leaf))
                      (.node 6975
                        (.node 6973
                          .leaf
                          .leaf)
                        (.node 6979
                          .leaf
                          .leaf)))))
                (.node 7051
                  (.node 7022
                    (.node 6987
                      (.node 6985
                        (.node 6984
                          .leaf
                          .leaf)
                        (.node 6986
                          .leaf
                          .leaf))
                      (.node 7014
                        (.node 7006
                          .leaf
                          .leaf)
                        (.node 7018
                          .leaf
                          .leaf)))
                    (.node 7047
                      (.node 7030
                        (.node 7026
                          .leaf
                          .leaf)
                        (.node 7046
                          .leaf
                          .leaf))
                      (.node 7049
                        (.node 7048
                          .leaf
                          .leaf)
                        (.node 7050
                          .leaf
                          .leaf))))
                  (.node 7089
                    (.node 7079
                      (.node 7073
                        (.node 7071
                          .leaf
                          .leaf)
                        (.node 7077
                          .leaf
                          .leaf))
                      (.node 7085
                        (.node 7083
                          .leaf
                          .leaf)
                        (.node 7087
                          .leaf
                          .leaf)))
                    (.node 7109
                      (.node 7095
                        (.node 7093
                          .leaf
                          .leaf)
                        (.node 7097
                          .leaf
                          .leaf))
                      (.node 7112
                        (.node 7110
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 7341
                (.node 7223
                  (.node 7207
                    (.node 7163
                      (.node 7115
                        (.node 7114
                          .leaf
                          .leaf)
                        (.node 7123
                          .leaf
                          .leaf))
                      (.node 7203
                        (.node 7195
                          .leaf
                          .leaf)
                        (.node 7205
                          .leaf
                          .leaf)))
                    (.node 7215
                      (.node 7211
                        (.node 7209
                          .leaf
                          .leaf)
                        (.node 7213
                          .leaf
                          .leaf))
                      (.node 7219
                        (.node 7217
                          .leaf
                          .leaf)
                        (.node 7221
                          .leaf
                          .leaf))))
                  (.node 7282
                    (.node 7237
                      (.node 7235
                        (.node 7225
                          .leaf
                          .leaf)
                        (.node 7236
                          .leaf
                          .leaf))
                      (.node 7239
                        (.node 7238
                          .leaf
                          .leaf)
                        (.node 7274
                          .leaf
                          .leaf)))
                    (.node 7331
                      (.node 7325
                        (.node 7303
                          .leaf
                          .leaf)
                        (.node 7329
                          .leaf
                          .leaf))
                      (.node 7337
                        (.node 7335
                          .leaf
                          .leaf)
                        (.node 7339
                          .leaf
                          .leaf)))))
                (.node 7514
                  (.node 7367
                    (.node 7362
                      (.node 7347
                        (.node 7345
                          .leaf
                          .leaf)
                        (.node 7349
                          .leaf
                          .leaf))
                      (.node 7365
                        (.node 7364
                          .leaf
                          .leaf)
                        (.node 7366
                          .leaf
                          .leaf)))
                    (.node 7499
                      (.node 7391
                        (.node 7371
                          .leaf
                          .leaf)
                        (.node 7497
                          .leaf
                          .leaf))
                      (.node 7508
                        (.node 7500
                          .leaf
                          .leaf)
                        (.node 7513
                          .leaf
                          .leaf))))
                  (.node 7543
                    (.node 7529
                      (.node 7525
                        (.node 7516
                          .leaf
                          .leaf)
                        (.node 7528
                          .leaf
                          .leaf))
                      (.node 7535
                        (.node 7531
                          .leaf
                          .leaf)
                        (.node 7539
                          .leaf
                          .leaf)))
                    (.node 7555
                      (.node 7545
                        (.node 7544
                          .leaf
                          .leaf)
                        (.node 7546
                          .leaf
                          .leaf))
                      (.node 7562
                        (.node 7561
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 7994
              (.node 7783
                (.node 7736
                  (.node 7591
                    (.node 7573
                      (.node 7569
                        (.node 7566
                          .leaf
                          .leaf)
                        (.node 7570
                          .leaf
                          .leaf))
                      (.node 7575
                        (.node 7574
                          .leaf
                          .leaf)
                        (.node 7576
                          .leaf
                          .leaf)))
                    (.node 7607
                      (.node 7604
                        (.node 7595
                          .leaf
                          .leaf)
                        (.node 7605
                          .leaf
                          .leaf))
                      (.node 7631
                        (.node 7611
                          .leaf
                          .leaf)
                        (.node 7735
                          .leaf
                          .leaf))))
                  (.node 7753
                    (.node 7741
                      (.node 7739
                        (.node 7737
                          .leaf
                          .leaf)
                        (.node 7740
                          .leaf
                          .leaf))
                      (.node 7743
                        (.node 7742
                          .leaf
                          .leaf)
                        (.node 7745
                          .leaf
                          .leaf)))
                    (.node 7771
                      (.node 7755
                        (.node 7754
                          .leaf
                          .leaf)
                        (.node 7768
                          .leaf
                          .leaf))
                      (.node 7779
                        (.node 7777
                          .leaf
                          .leaf)
                        (.node 7780
                          .leaf
                          .leaf)))))
                (.node 7835
                  (.node 7809
                    (.node 7801
                      (.node 7786
                        (.node 7784
                          .leaf
                          .leaf)
                        (.node 7795
                          .leaf
                          .leaf))
                      (.node 7805
                        (.node 7802
                          .leaf
                          .leaf)
                        (.node 7806
                          .leaf
                          .leaf)))
                    (.node 7815
                      (.node 7813
                        (.node 7810
                          .leaf
                          .leaf)
                        (.node 7814
                          .leaf
                          .leaf))
                      (.node 7831
                        (.node 7816
                          .leaf
                          .leaf)
                        (.node 7832
                          .leaf
                          .leaf))))
                  (.node 7976
                    (.node 7846
                      (.node 7844
                        (.node 7839
                          .leaf
                          .leaf)
                        (.node 7845
                          .leaf
                          .leaf))
                      (.node 7851
                        (.node 7847
                          .leaf
                          .leaf)
                        (.node 7871
                          .leaf
                          .leaf)))
                    (.node 7984
                      (.node 7980
                        (.node 7979
                          .leaf
                          .leaf)
                        (.node 7981
                          .leaf
                          .leaf))
                      (.node 7993
                        (.node 7989
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 8225
                (.node 8070
                  (.node 8020
                    (.node 8008
                      (.node 7996
                        (.node 7995
                          .leaf
                          .leaf)
                        (.node 8005
                          .leaf
                          .leaf))
                      (.node 8010
                        (.node 8009
                          .leaf
                          .leaf)
                        (.node 8018
                          .leaf
                          .leaf)))
                    (.node 8035
                      (.node 8024
                        (.node 8023
                          .leaf
                          .leaf)
                        (.node 8026
                          .leaf
                          .leaf))
                      (.node 8066
                        (.node 8053
                          .leaf
                          .leaf)
                        (.node 8069
                          .leaf
                          .leaf))))
                  (.node 8091
                    (.node 8083
                      (.node 8074
                        (.node 8073
                          .leaf
                          .leaf)
                        (.node 8075
                          .leaf
                          .leaf))
                      (.node 8085
                        (.node 8084
                          .leaf
                          .leaf)
                        (.node 8087
                          .leaf
                          .leaf)))
                    (.node 8217
                      (.node 8215
                        (.node 8111
                          .leaf
                          .leaf)
                        (.node 8216
                          .leaf
                          .leaf))
                      (.node 8221
                        (.node 8219
                          .leaf
                          .leaf)
                        (.node 8223
                          .leaf
                          .leaf)))))
                (.node 8282
                  (.node 8259
                    (.node 8251
                      (.node 8234
                        (.node 8233
                          .leaf
                          .leaf)
                        (.node 8235
                          .leaf
                          .leaf))
                      (.node 8256
                        (.node 8252
                          .leaf
                          .leaf)
                        (.node 8257
                          .leaf
                          .leaf)))
                    (.node 8266
                      (.node 8264
                        (.node 8260
                          .leaf
                          .leaf)
                        (.node 8265
                          .leaf
                          .leaf))
                      (.node 8279
                        (.node 8275
                          .leaf
                          .leaf)
                        (.node 8281
                          .leaf
                          .leaf))))
                  (.node 8323
                    (.node 8294
                      (.node 8286
                        (.node 8285
                          .leaf
                          .leaf)
                        (.node 8293
                          .leaf
                          .leaf))
                      (.node 8307
                        (.node 8295
                          .leaf
                          .leaf)
                        (.node 8319
                          .leaf
                          .leaf)))
                    (.node 8351
                      (.node 8327
                        (.node 8326
                          .leaf
                          .leaf)
                        (.node 8331
                          .leaf
                          .leaf))
                      (.node 8459
                        (.node 8456
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 9165
            (.node 8811
              (.node 8697
                (.node 8547
                  (.node 8503
                    (.node 8476
                      (.node 8473
                        (.node 8469
                          .leaf
                          .leaf)
                        (.node 8474
                          .leaf
                          .leaf))
                      (.node 8489
                        (.node 8485
                          .leaf
                          .leaf)
                        (.node 8490
                          .leaf
                          .leaf)))
                    (.node 8523
                      (.node 8515
                        (.node 8504
                          .leaf
                          .leaf)
                        (.node 8519
                          .leaf
                          .leaf))
                      (.node 8534
                        (.node 8533
                          .leaf
                          .leaf)
                        (.node 8535
                          .leaf
                          .leaf))))
                  (.node 8564
                    (.node 8554
                      (.node 8550
                        (.node 8549
                          .leaf
                          .leaf)
                        (.node 8553
                          .leaf
                          .leaf))
                      (.node 8559
                        (.node 8557
                          .leaf
                          .leaf)
                        (.node 8563
                          .leaf
                          .leaf)))
                    (.node 8571
                      (.node 8566
                        (.node 8565
                          .leaf
                          .leaf)
                        (.node 8567
                          .leaf
                          .leaf))
                      (.node 8695
                        (.node 8591
                          .leaf
                          .leaf)
                        (.node 8696
                          .leaf
                          .leaf)))))
                (.node 8767
                  (.node 8725
                    (.node 8705
                      (.node 8701
                        (.node 8699
                          .leaf
                          .leaf)
                        (.node 8703
                          .leaf
                          .leaf))
                      (.node 8714
                        (.node 8713
                          .leaf
                          .leaf)
                        (.node 8715
                          .leaf
                          .leaf)))
                    (.node 8739
                      (.node 8730
                        (.node 8729
                          .leaf
                          .leaf)
                        (.node 8731
                          .leaf
                          .leaf))
                      (.node 8744
                        (.node 8743
                          .leaf
                          .leaf)
                        (.node 8746
                          .leaf
                          .leaf))))
                  (.node 8798
                    (.node 8790
                      (.node 8787
                        (.node 8776
                          .leaf
                          .leaf)
                        (.node 8789
                          .leaf
                          .leaf))
                      (.node 8794
                        (.node 8792
                          .leaf
                          .leaf)
                        (.node 8797
                          .leaf
                          .leaf)))
                    (.node 8805
                      (.node 8803
                        (.node 8799
                          .leaf
                          .leaf)
                        (.node 8804
                          .leaf
                          .leaf))
                      (.node 8807
                        (.node 8806
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 8956
                (.node 8908
                  (.node 8880
                    (.node 8860
                      (.node 8852
                        (.node 8831
                          .leaf
                          .leaf)
                        (.node 8858
                          .leaf
                          .leaf))
                      (.node 8866
                        (.node 8864
                          .leaf
                          .leaf)
                        (.node 8876
                          .leaf
                          .leaf)))
                    (.node 8893
                      (.node 8886
                        (.node 8882
                          .leaf
                          .leaf)
                        (.node 8890
                          .leaf
                          .leaf))
                      (.node 8895
                        (.node 8894
                          .leaf
                          .leaf)
                        (.node 8896
                          .leaf
                          .leaf))))
                  (.node 8936
                    (.node 8927
                      (.node 8923
                        (.node 8920
                          .leaf
                          .leaf)
                        (.node 8926
                          .leaf
                          .leaf))
                      (.node 8929
                        (.node 8928
                          .leaf
                          .leaf)
                        (.node 8930
                          .leaf
                          .leaf)))
                    (.node 8951
                      (.node 8946
                        (.node 8942
                          .leaf
                          .leaf)
                        (.node 8950
                          .leaf
                          .leaf))
                      (.node 8954
                        (.node 8953
                          .leaf
                          .leaf)
                        (.node 8955
                          .leaf
                          .leaf)))))
                (.node 9103
                  (.node 9006
                    (.node 8984
                      (.node 8976
                        (.node 8972
                          .leaf
                          .leaf)
                        (.node 8980
                          .leaf
                          .leaf))
                      (.node 8986
                        (.node 8985
                          .leaf
                          .leaf)
                        (.node 9002
                          .leaf
                          .leaf)))
                    (.node 9051
                      (.node 9015
                        (.node 9014
                          .leaf
                          .leaf)
                        (.node 9047
                          .leaf
                          .leaf))
                      (.node 9086
                        (.node 9071
                          .leaf
                          .leaf)
                        (.node 9090
                          .leaf
                          .leaf))))
                  (.node 9148
                    (.node 9124
                      (.node 9116
                        (.node 9104
                          .leaf
                          .leaf)
                        (.node 9120
                          .leaf
                          .leaf))
                      (.node 9134
                        (.node 9133
                          .leaf
                          .leaf)
                        (.node 9135
                          .leaf
                          .leaf)))
                    (.node 9160
                      (.node 9154
                        (.node 9150
                          .leaf
                          .leaf)
                        (.node 9158
                          .leaf
                          .leaf))
                      (.node 9164
                        (.node 9163
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 9616
              (.node 9400
                (.node 9285
                  (.node 9218
                    (.node 9210
                      (.node 9176
                        (.node 9166
                          .leaf
                          .leaf)
                        (.node 9193
                          .leaf
                          .leaf))
                      (.node 9214
                        (.node 9212
                          .leaf
                          .leaf)
                        (.node 9216
                          .leaf
                          .leaf)))
                    (.node 9226
                      (.node 9224
                        (.node 9220
                          .leaf
                          .leaf)
                        (.node 9225
                          .leaf
                          .leaf))
                      (.node 9274
                        (.node 9270
                          .leaf
                          .leaf)
                        (.node 9284
                          .leaf
                          .leaf))))
                  (.node 9343
                    (.node 9326
                      (.node 9291
                        (.node 9287
                          .leaf
                          .leaf)
                        (.node 9311
                          .leaf
                          .leaf))
                      (.node 9332
                        (.node 9330
                          .leaf
                          .leaf)
                        (.node 9340
                          .leaf
                          .leaf)))
                    (.node 9376
                      (.node 9346
                        (.node 9344
                          .leaf
                          .leaf)
                        (.node 9368
                          .leaf
                          .leaf))
                      (.node 9390
                        (.node 9388
                          .leaf
                          .leaf)
                        (.node 9398
                          .leaf
                          .leaf)))))
                (.node 9512
                  (.node 9454
                    (.node 9416
                      (.node 9404
                        (.node 9403
                          .leaf
                          .leaf)
                        (.node 9406
                          .leaf
                          .leaf))
                      (.node 9450
                        (.node 9433
                          .leaf
                          .leaf)
                        (.node 9452
                          .leaf
                          .leaf)))
                    (.node 9464
                      (.node 9458
                        (.node 9456
                          .leaf
                          .leaf)
                        (.node 9460
                          .leaf
                          .leaf))
                      (.node 9466
                        (.node 9465
                          .leaf
                          .leaf)
                        (.node 9510
                          .leaf
                          .leaf))))
                  (.node 9551
                    (.node 9525
                      (.node 9518
                        (.node 9514
                          .leaf
                          .leaf)
                        (.node 9524
                          .leaf
                          .leaf))
                      (.node 9527
                        (.node 9526
                          .leaf
                          .leaf)
                        (.node 9531
                          .leaf
                          .leaf)))
                    (.node 9583
                      (.node 9570
                        (.node 9566
                          .leaf
                          .leaf)
                        (.node 9572
                          .leaf
                          .leaf))
                      (.node 9608
                        (.node 9584
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 9772
                (.node 9692
                  (.node 9646
                    (.node 9638
                      (.node 9632
                        (.node 9630
                          .leaf
                          .leaf)
                        (.node 9636
                          .leaf
                          .leaf))
                      (.node 9644
                        (.node 9640
                          .leaf
                          .leaf)
                        (.node 9645
                          .leaf
                          .leaf)))
                    (.node 9673
                      (.node 9660
                        (.node 9656
                          .leaf
                          .leaf)
                        (.node 9664
                          .leaf
                          .leaf))
                      (.node 9675
                        (.node 9674
                          .leaf
                          .leaf)
                        (.node 9690
                          .leaf
                          .leaf))))
                  (.node 9758
                    (.node 9704
                      (.node 9696
                        (.node 9694
                          .leaf
                          .leaf)
                        (.node 9698
                          .leaf
                          .leaf))
                      (.node 9706
                        (.node 9705
                          .leaf
                          .leaf)
                        (.node 9746
                          .leaf
                          .leaf)))
                    (.node 9768
                      (.node 9766
                        (.node 9763
                          .leaf
                          .leaf)
                        (.node 9767
                          .leaf
                          .leaf))
                      (.node 9770
                        (.node 9769
                          .leaf
                          .leaf)
                        (.node 9771
                          .leaf
                          .leaf)))))
                (.node 9789
                  (.node 9780
                    (.node 9776
                      (.node 9774
                        (.node 9773
                          .leaf
                          .leaf)
                        (.node 9775
                          .leaf
                          .leaf))
                      (.node 9778
                        (.node 9777
                          .leaf
                          .leaf)
                        (.node 9779
                          .leaf
                          .leaf)))
                    (.node 9785
                      (.node 9783
                        (.node 9781
                          .leaf
                          .leaf)
                        (.node 9784
                          .leaf
                          .leaf))
                      (.node 9787
                        (.node 9786
                          .leaf
                          .leaf)
                        (.node 9788
                          .leaf
                          .leaf))))
                  (.node 9799
                    (.node 9793
                      (.node 9791
                        (.node 9790
                          .leaf
                          .leaf)
                        (.node 9792
                          .leaf
                          .leaf))
                      (.node 9795
                        (.node 9794
                          .leaf
                          .leaf)
                        (.node 9796
                          .leaf
                          .leaf)))
                    (.node 9900
                      (.node 9803
                        (.node 9802
                          .leaf
                          .leaf)
                        (.node 9804
                          .leaf
                          .leaf))
                      (.node 9902
                        (.node 9901
                          .leaf
                          .leaf)
                        .leaf))))))))
        (.node 11014
          (.node 10165
            (.node 10006
              (.node 9967
                (.node 9935
                  (.node 9923
                    (.node 9907
                      (.node 9905
                        (.node 9904
                          .leaf
                          .leaf)
                        (.node 9906
                          .leaf
                          .leaf))
                      (.node 9909
                        (.node 9908
                          .leaf
                          .leaf)
                        (.node 9922
                          .leaf
                          .leaf)))
                    (.node 9930
                      (.node 9927
                        (.node 9926
                          .leaf
                          .leaf)
                        (.node 9928
                          .leaf
                          .leaf))
                      (.node 9932
                        (.node 9931
                          .leaf
                          .leaf)
                        (.node 9934
                          .leaf
                          .leaf))))
                  (.node 9959
                    (.node 9955
                      (.node 9953
                        (.node 9952
                          .leaf
                          .leaf)
                        (.node 9954
                          .leaf
                          .leaf))
                      (.node 9957
                        (.node 9956
                          .leaf
                          .leaf)
                        (.node 9958
                          .leaf
                          .leaf)))
                    (.node 9963
                      (.node 9961
                        (.node 9960
                          .leaf
                          .leaf)
                        (.node 9962
                          .leaf
                          .leaf))
                      (.node 9965
                        (.node 9964
                          .leaf
                          .leaf)
                        (.node 9966
                          .leaf
                          .leaf)))))
                (.node 9991
                  (.node 9982
                    (.node 9975
                      (.node 9971
                        (.node 9970
                          .leaf
                          .leaf)
                        (.node 9974
                          .leaf
                          .leaf))
                      (.node 9978
                        (.node 9976
                          .leaf
                          .leaf)
                        (.node 9979
                          .leaf
                          .leaf)))
                    (.node 9987
                      (.node 9984
                        (.node 9983
                          .leaf
                          .leaf)
                        (.node 9985
                          .leaf
                          .leaf))
                      (.node 9989
                        (.node 9988
                          .leaf
                          .leaf)
                        (.node 9990
                          .leaf
                          .leaf))))
                  (.node 9999
                    (.node 9995
                      (.node 9993
                        (.node 9992
                          .leaf
                          .leaf)
                        (.node 9994
                          .leaf
                          .leaf))
                      (.node 9997
                        (.node 9996
                          .leaf
                          .leaf)
                        (.node 9998
                          .leaf
                          .leaf)))
                    (.node 10003
                      (.node 10001
                        (.node 10000
                          .leaf
                          .leaf)
                        (.node 10002
                          .leaf
                          .leaf))
                      (.node 10005
                        (.node 10004
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 10103
                (.node 10061
                  (.node 10014
                    (.node 10010
                      (.node 10008
                        (.node 10007
                          .leaf
                          .leaf)
                        (.node 10009
                          .leaf
                          .leaf))
                      (.node 10012
                        (.node 10011
                          .leaf
                          .leaf)
                        (.node 10013
                          .leaf
                          .leaf)))
                    (.node 10032
                      (.node 10020
                        (.node 10015
                          .leaf
                          .leaf)
                        (.node 10024
                          .leaf
                          .leaf))
                      (.node 10035
                        (.node 10034
                          .leaf
                          .leaf)
                        (.node 10036
                          .leaf
                          .leaf))))
                  (.node 10087
                    (.node 10079
                      (.node 10073
                        (.node 10063
                          .leaf
                          .leaf)
                        (.node 10075
                          .leaf
                          .leaf))
                      (.node 10083
                        (.node 10081
                          .leaf
                          .leaf)
                        (.node 10085
                          .leaf
                          .leaf)))
                    (.node 10095
                      (.node 10091
                        (.node 10089
                          .leaf
                          .leaf)
                        (.node 10093
                          .leaf
                          .leaf))
                      (.node 10099
                        (.node 10097
                          .leaf
                          .leaf)
                        (.node 10101
                          .leaf
                          .leaf)))))
                (.node 10133
                  (.node 10119
                    (.node 10111
                      (.node 10107
                        (.node 10105
                          .leaf
                          .leaf)
                        (.node 10109
                          .leaf
                          .leaf))
                      (.node 10115
                        (.node 10113
                          .leaf
                          .leaf)
                        (.node 10117
                          .leaf
                          .leaf)))
                    (.node 10127
                      (.node 10123
                        (.node 10121
                          .leaf
                          .leaf)
                        (.node 10125
                          .leaf
                          .leaf))
                      (.node 10131
                        (.node 10129
                          .leaf
                          .leaf)
                        (.node 10132
                          .leaf
                          .leaf))))
                  (.node 10141
                    (.node 10137
                      (.node 10135
                        (.node 10134
                          .leaf
                          .leaf)
                        (.node 10136
                          .leaf
                          .leaf))
                      (.node 10139
                        (.node 10138
                          .leaf
                          .leaf)
                        (.node 10140
                          .leaf
                          .leaf)))
                    (.node 10159
                      (.node 10155
                        (.node 10153
                          .leaf
                          .leaf)
                        (.node 10157
                          .leaf
                          .leaf))
                      (.node 10163
                        (.node 10161
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 10372
              (.node 10225
                (.node 10192
                  (.node 10181
                    (.node 10173
                      (.node 10169
                        (.node 10167
                          .leaf
                          .leaf)
                        (.node 10171
                          .leaf
                          .leaf))
                      (.node 10177
                        (.node 10175
                          .leaf
                          .leaf)
                        (.node 10179
                          .leaf
                          .leaf)))
                    (.node 10188
                      (.node 10184
                        (.node 10183
                          .leaf
                          .leaf)
                        (.node 10186
                          .leaf
                          .leaf))
                      (.node 10190
                        (.node 10189
                          .leaf
                          .leaf)
                        (.node 10191
                          .leaf
                          .leaf))))
                  (.node 10209
                    (.node 10201
                      (.node 10196
                        (.node 10194
                          .leaf
                          .leaf)
                        (.node 10198
                          .leaf
                          .leaf))
                      (.node 10205
                        (.node 10203
                          .leaf
                          .leaf)
                        (.node 10207
                          .leaf
                          .leaf)))
                    (.node 10217
                      (.node 10213
                        (.node 10211
                          .leaf
                          .leaf)
                        (.node 10215
                          .leaf
                          .leaf))
                      (.node 10221
                        (.node 10219
                          .leaf
                          .leaf)
                        (.node 10223
                          .leaf
                          .leaf)))))
                (.node 10257
                  (.node 10241
                    (.node 10233
                      (.node 10229
                        (.node 10227
                          .leaf
                          .leaf)
                        (.node 10231
                          .leaf
                          .leaf))
                      (.node 10237
                        (.node 10235
                          .leaf
                          .leaf)
                        (.node 10239
                          .leaf
                          .leaf)))
                    (.node 10248
                      (.node 10245
                        (.node 10243
                          .leaf
                          .leaf)
                        (.node 10247
                          .leaf
                          .leaf))
                      (.node 10252
                        (.node 10251
                          .leaf
                          .leaf)
                        (.node 10255
                          .leaf
                          .leaf))))
                  (.node 10365
                    (.node 10291
                      (.node 10263
                        (.node 10258
                          .leaf
                          .leaf)
                        (.node 10268
                          .leaf
                          .leaf))
                      (.node 10323
                        (.node 10307
                          .leaf
                          .leaf)
                        (.node 10364
                          .leaf
                          .leaf)))
                    (.node 10369
                      (.node 10367
                        (.node 10366
                          .leaf
                          .leaf)
                        (.node 10368
                          .leaf
                          .leaf))
                      (.node 10371
                        (.node 10370
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 10905
                (.node 10830
                  (.node 10601
                    (.node 10597
                      (.node 10500
                        (.node 10373
                          .leaf
                          .leaf)
                        (.node 10596
                          .leaf
                          .leaf))
                      (.node 10599
                        (.node 10598
                          .leaf
                          .leaf)
                        (.node 10600
                          .leaf
                          .leaf)))
                    (.node 10605
                      (.node 10603
                        (.node 10602
                          .leaf
                          .leaf)
                        (.node 10604
                          .leaf
                          .leaf))
                      (.node 10828
                        (.node 10732
                          .leaf
                          .leaf)
                        (.node 10829
                          .leaf
                          .leaf))))
                  (.node 10867
                    (.node 10834
                      (.node 10832
                        (.node 10831
                          .leaf
                          .leaf)
                        (.node 10833
                          .leaf
                          .leaf))
                      (.node 10836
                        (.node 10835
                          .leaf
                          .leaf)
                        (.node 10837
                          .leaf
                          .leaf)))
                    (.node 10897
                      (.node 10875
                        (.node 10871
                          .leaf
                          .leaf)
                        (.node 10879
                          .leaf
                          .leaf))
                      (.node 10901
                        (.node 10899
                          .leaf
                          .leaf)
                        (.node 10903
                          .leaf
                          .leaf)))))
                (.node 10975
                  (.node 10937
                    (.node 10929
                      (.node 10909
                        (.node 10907
                          .leaf
                          .leaf)
                        (.node 10911
                          .leaf
                          .leaf))
                      (.node 10933
                        (.node 10931
                          .leaf
                          .leaf)
                        (.node 10935
                          .leaf
                          .leaf)))
                    (.node 10964
                      (.node 10941
                        (.node 10939
                          .leaf
                          .leaf)
                        (.node 10943
                          .leaf
                          .leaf))
                      (.node 10973
                        (.node 10972
                          .leaf
                          .leaf)
                        (.node 10974
                          .leaf
                          .leaf))))
                  (.node 10983
                    (.node 10979
                      (.node 10977
                        (.node 10976
                          .leaf
                          .leaf)
                        (.node 10978
                          .leaf
                          .leaf))
                      (.node 10981
                        (.node 10980
                          .leaf
                          .leaf)
                        (.node 10982
                          .leaf
                          .leaf)))
                    (.node 10987
                      (.node 10985
                        (.node 10984
                          .leaf
                          .leaf)
                        (.node 10986
                          .leaf
                          .leaf))
                      (.node 11013
                        (.node 11012
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 11371
            (.node 11165
              (.node 11127
                (.node 11103
                  (.node 11095
                    (.node 11091
                      (.node 11016
                        (.node 11015
                          .leaf
                          .leaf)
                        (.node 11090
                          .leaf
                          .leaf))
                      (.node 11093
                        (.node 11092
                          .leaf
                          .leaf)
                        (.node 11094
                          .leaf
                          .leaf)))
                    (.node 11099
                      (.node 11097
                        (.node 11096
                          .leaf
                          .leaf)
                        (.node 11098
                          .leaf
                          .leaf))
                      (.node 11101
                        (.node 11100
                          .leaf
                          .leaf)
                        (.node 11102
                          .leaf
                          .leaf))))
                  (.node 11119
                    (.node 11115
                      (.node 11105
                        (.node 11104
                          .leaf
                          .leaf)
                        (.node 11114
                          .leaf
                          .leaf))
                      (.node 11117
                        (.node 11116
                          .leaf
                          .leaf)
                        (.node 11118
                          .leaf
                          .leaf)))
                    (.node 11123
                      (.node 11121
                        (.node 11120
                          .leaf
                          .leaf)
                        (.node 11122
                          .leaf
                          .leaf))
                      (.node 11125
                        (.node 11124
                          .leaf
                          .leaf)
                        (.node 11126
                          .leaf
                          .leaf)))))
                (.node 11145
                  (.node 11135
                    (.node 11131
                      (.node 11129
                        (.node 11128
                          .leaf
                          .leaf)
                        (.node 11130
                          .leaf
                          .leaf))
                      (.node 11133
                        (.node 11132
                          .leaf
                          .leaf)
                        (.node 11134
                          .leaf
                          .leaf)))
                    (.node 11140
                      (.node 11137
                        (.node 11136
                          .leaf
                          .leaf)
                        (.node 11138
                          .leaf
                          .leaf))
                      (.node 11142
                        (.node 11141
                          .leaf
                          .leaf)
                        (.node 11144
                          .leaf
                          .leaf))))
                  (.node 11158
                    (.node 11154
                      (.node 11152
                        (.node 11151
                          .leaf
                          .leaf)
                        (.node 11153
                          .leaf
                          .leaf))
                      (.node 11156
                        (.node 11155
                          .leaf
                          .leaf)
                        (.node 11157
                          .leaf
                          .leaf)))
                    (.node 11162
                      (.node 11160
                        (.node 11159
                          .leaf
                          .leaf)
                        (.node 11161
                          .leaf
                          .leaf))
                      (.node 11164
                        (.node 11163
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 11197
                (.node 11181
                  (.node 11173
                    (.node 11169
                      (.node 11167
                        (.node 11166
                          .leaf
                          .leaf)
                        (.node 11168
                          .leaf
                          .leaf))
                      (.node 11171
                        (.node 11170
                          .leaf
                          .leaf)
                        (.node 11172
                          .leaf
                          .leaf)))
                    (.node 11177
                      (.node 11175
                        (.node 11174
                          .leaf
                          .leaf)
                        (.node 11176
                          .leaf
                          .leaf))
                      (.node 11179
                        (.node 11178
                          .leaf
                          .leaf)
                        (.node 11180
                          .leaf
                          .leaf))))
                  (.node 11189
                    (.node 11185
                      (.node 11183
                        (.node 11182
                          .leaf
                          .leaf)
                        (.node 11184
                          .leaf
                          .leaf))
                      (.node 11187
                        (.node 11186
                          .leaf
                          .leaf)
                        (.node 11188
                          .leaf
                          .leaf)))
                    (.node 11193
                      (.node 11191
                        (.node 11190
                          .leaf
                          .leaf)
                        (.node 11192
                          .leaf
                          .leaf))
                      (.node 11195
                        (.node 11194
                          .leaf
                          .leaf)
                        (.node 11196
                          .leaf
                          .leaf)))))
                (.node 11267
                  (.node 11209
                    (.node 11201
                      (.node 11199
                        (.node 11198
                          .leaf
                          .leaf)
                        (.node 11200
                          .leaf
                          .leaf))
                      (.node 11205
                        (.node 11203
                          .leaf
                          .leaf)
                        (.node 11207
                          .leaf
                          .leaf)))
                    (.node 11216
                      (.node 11214
                        (.node 11213
                          .leaf
                          .leaf)
                        (.node 11215
                          .leaf
                          .leaf))
                      (.node 11265
                        (.node 11264
                          .leaf
                          .leaf)
                        (.node 11266
                          .leaf
                          .leaf))))
                  (.node 11356
                    (.node 11352
                      (.node 11350
                        (.node 11268
                          .leaf
                          .leaf)
                        (.node 11351
                          .leaf
                          .leaf))
                      (.node 11354
                        (.node 11353
                          .leaf
                          .leaf)
                        (.node 11355
                          .leaf
                          .leaf)))
                    (.node 11368
                      (.node 11366
                        (.node 11357
                          .leaf
                          .leaf)
                        (.node 11367
                          .leaf
                          .leaf))
                      (.node 11370
                        (.node 11369
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 14924
              (.node 12528
                (.node 12020
                  (.node 11520
                    (.node 11516
                      (.node 11373
                        (.node 11372
                          .leaf
                          .leaf)
                        (.node 11468
                          .leaf
                          .leaf))
                      (.node 11518
                        (.node 11517
                          .leaf
                          .leaf)
                        (.node 11519
                          .leaf
                          .leaf)))
                    (.node 11770
                      (.node 11768
                        (.node 11720
                          .leaf
                          .leaf)
                        (.node 11769
                          .leaf
                          .leaf))
                      (.node 11772
                        (.node 11771
                          .leaf
                          .leaf)
                        (.node 11972
                          .leaf
                          .leaf))))
                  (.node 12274
                    (.node 12024
                      (.node 12022
                        (.node 12021
                          .leaf
                          .leaf)
                        (.node 12023
                          .leaf
                          .leaf))
                      (.node 12272
                        (.node 12224
                          .leaf
                          .leaf)
                        (.node 12273
                          .leaf
                          .leaf)))
                    (.node 12524
                      (.node 12276
                        (.node 12275
                          .leaf
                          .leaf)
                        (.node 12476
                          .leaf
                          .leaf))
                      (.node 12526
                        (.node 12525
                          .leaf
                          .leaf)
                        (.node 12527
                          .leaf
                          .leaf)))))
                (.node 13282
                  (.node 13028
                    (.node 12778
                      (.node 12776
                        (.node 12728
                          .leaf
                          .leaf)
                        (.node 12777
                          .leaf
                          .leaf))
                      (.node 12780
                        (.node 12779
                          .leaf
                          .leaf)
                        (.node 12980
                          .leaf
                          .leaf)))
                    (.node 13032
                      (.node 13030
                        (.node 13029
                          .leaf
                          .leaf)
                        (.node 13031
                          .leaf
                          .leaf))
                      (.node 13280
                        (.node 13232
                          .leaf
                          .leaf)
                        (.node 13281
                          .leaf
                          .leaf))))
                  (.node 13988
                    (.node 13508
                      (.node 13284
                        (.node 13283
                          .leaf
                          .leaf)
                        (.node 13484
                          .leaf
                          .leaf))
                      (.node 13748
                        (.node 13724
                          .leaf
                          .leaf)
                        (.node 13964
                          .leaf
                          .leaf)))
                    (.node 14468
                      (.node 14228
                        (.node 14204
                          .leaf
                          .leaf)
                        (.node 14444
                          .leaf
                          .leaf))
                      (.node 14708
                        (.node 14684
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 15908
                (.node 15892
                  (.node 15884
                    (.node 15404
                      (.node 15164
                        (.node 14948
                          .leaf
                          .leaf)
                        (.node 15188
                          .leaf
                          .leaf))
                      (.node 15644
                        (.node 15428
                          .leaf
                          .leaf)
                        (.node 15668
                          .leaf
                          .leaf)))
                    (.node 15888
                      (.node 15886
                        (.node 15885
                          .leaf
                          .leaf)
                        (.node 15887
                          .leaf
                          .leaf))
                      (.node 15890
                        (.node 15889
                          .leaf
                          .leaf)
                        (.node 15891
                          .leaf
                          .leaf))))
                  (.node 15900
                    (.node 15896
                      (.node 15894
                        (.node 15893
                          .leaf
                          .leaf)
                        (.node 15895
                          .leaf
                          .leaf))
                      (.node 15898
                        (.node 15897
                          .leaf
                          .leaf)
                        (.node 15899
                          .leaf
                          .leaf)))
                    (.node 15904
                      (.node 15902
                        (.node 15901
                          .leaf
                          .leaf)
                        (.node 15903
                          .leaf
                          .leaf))
                      (.node 15906
                        (.node 15905
                          .leaf
                          .leaf)
                        (.node 15907
                          .leaf
                          .leaf)))))
                (.node 15932
                  (.node 15916
                    (.node 15912
                      (.node 15910
                        (.node 15909
                          .leaf
                          .leaf)
                        (.node 15911
                          .leaf
                          .leaf))
                      (.node 15914
                        (.node 15913
                          .leaf
                          .leaf)
                        (.node 15915
                          .leaf
                          .leaf)))
                    (.node 15920
                      (.node 15918
                        (.node 15917
                          .leaf
                          .leaf)
                        (.node 15919
                          .leaf
                          .leaf))
                      (.node 15923
                        (.node 15921
                          .leaf
                          .leaf)
                        (.node 15931
                          .leaf
                          .leaf))))
                  (.node 15940
                    (.node 15936
                      (.node 15934
                        (.node 15933
                          .leaf
                          .leaf)
                        (.node 15935
                          .leaf
                          .leaf))
                      (.node 15938
                        (.node 15937
                          .leaf
                          .leaf)
                        (.node 15939
                          .leaf
                          .leaf)))
                    (.node 15944
                      (.node 15942
                        (.node 15941
                          .leaf
                          .leaf)
                        (.node 15943
                          .leaf
                          .leaf))
                      (.node 15946
                        (.node 15945
                          .leaf
                          .leaf)
                        .leaf)))))))))
      (.node 16451
        (.node 16199
          (.node 16073
            (.node 16010
              (.node 15979
                (.node 15963
                  (.node 15955
                    (.node 15951
                      (.node 15949
                        (.node 15948
                          .leaf
                          .leaf)
                        (.node 15950
                          .leaf
                          .leaf))
                      (.node 15953
                        (.node 15952
                          .leaf
                          .leaf)
                        (.node 15954
                          .leaf
                          .leaf)))
                    (.node 15959
                      (.node 15957
                        (.node 15956
                          .leaf
                          .leaf)
                        (.node 15958
                          .leaf
                          .leaf))
                      (.node 15961
                        (.node 15960
                          .leaf
                          .leaf)
                        (.node 15962
                          .leaf
                          .leaf))))
                  (.node 15971
                    (.node 15967
                      (.node 15965
                        (.node 15964
                          .leaf
                          .leaf)
                        (.node 15966
                          .leaf
                          .leaf))
                      (.node 15969
                        (.node 15968
                          .leaf
                          .leaf)
                        (.node 15970
                          .leaf
                          .leaf)))
                    (.node 15975
                      (.node 15973
                        (.node 15972
                          .leaf
                          .leaf)
                        (.node 15974
                          .leaf
                          .leaf))
                      (.node 15977
                        (.node 15976
                          .leaf
                          .leaf)
                        (.node 15978
                          .leaf
                          .leaf)))))
                (.node 15995
                  (.node 15987
                    (.node 15983
                      (.node 15981
                        (.node 15980
                          .leaf
                          .leaf)
                        (.node 15982
                          .leaf
                          .leaf))
                      (.node 15985
                        (.node 15984
                          .leaf
                          .leaf)
                        (.node 15986
                          .leaf
                          .leaf)))
                    (.node 15991
                      (.node 15989
                        (.node 15988
                          .leaf
                          .leaf)
                        (.node 15990
                          .leaf
                          .leaf))
                      (.node 15993
                        (.node 15992
                          .leaf
                          .leaf)
                        (.node 15994
                          .leaf
                          .leaf))))
                  (.node 16003
                    (.node 15999
                      (.node 15997
                        (.node 15996
                          .leaf
                          .leaf)
                        (.node 15998
                          .leaf
                          .leaf))
                      (.node 16001
                        (.node 16000
                          .leaf
                          .leaf)
                        (.node 16002
                          .leaf
                          .leaf)))
                    (.node 16007
                      (.node 16005
                        (.node 16004
                          .leaf
                          .leaf)
                        (.node 16006
                          .leaf
                          .leaf))
                      (.node 16009
                        (.node 16008
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16042
                (.node 16026
                  (.node 16018
                    (.node 16014
                      (.node 16012
                        (.node 16011
                          .leaf
                          .leaf)
                        (.node 16013
                          .leaf
                          .leaf))
                      (.node 16016
                        (.node 16015
                          .leaf
                          .leaf)
                        (.node 16017
                          .leaf
                          .leaf)))
                    (.node 16022
                      (.node 16020
                        (.node 16019
                          .leaf
                          .leaf)
                        (.node 16021
                          .leaf
                          .leaf))
                      (.node 16024
                        (.node 16023
                          .leaf
                          .leaf)
                        (.node 16025
                          .leaf
                          .leaf))))
                  (.node 16034
                    (.node 16030
                      (.node 16028
                        (.node 16027
                          .leaf
                          .leaf)
                        (.node 16029
                          .leaf
                          .leaf))
                      (.node 16032
                        (.node 16031
                          .leaf
                          .leaf)
                        (.node 16033
                          .leaf
                          .leaf)))
                    (.node 16038
                      (.node 16036
                        (.node 16035
                          .leaf
                          .leaf)
                        (.node 16037
                          .leaf
                          .leaf))
                      (.node 16040
                        (.node 16039
                          .leaf
                          .leaf)
                        (.node 16041
                          .leaf
                          .leaf)))))
                (.node 16058
                  (.node 16050
                    (.node 16046
                      (.node 16044
                        (.node 16043
                          .leaf
                          .leaf)
                        (.node 16045
                          .leaf
                          .leaf))
                      (.node 16048
                        (.node 16047
                          .leaf
                          .leaf)
                        (.node 16049
                          .leaf
                          .leaf)))
                    (.node 16054
                      (.node 16052
                        (.node 16051
                          .leaf
                          .leaf)
                        (.node 16053
                          .leaf
                          .leaf))
                      (.node 16056
                        (.node 16055
                          .leaf
                          .leaf)
                        (.node 16057
                          .leaf
                          .leaf))))
                  (.node 16066
                    (.node 16062
                      (.node 16060
                        (.node 16059
                          .leaf
                          .leaf)
                        (.node 16061
                          .leaf
                          .leaf))
                      (.node 16064
                        (.node 16063
                          .leaf
                          .leaf)
                        (.node 16065
                          .leaf
                          .leaf)))
                    (.node 16070
                      (.node 16068
                        (.node 16067
                          .leaf
                          .leaf)
                        (.node 16069
                          .leaf
                          .leaf))
                      (.node 16072
                        (.node 16071
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 16136
              (.node 16105
                (.node 16089
                  (.node 16081
                    (.node 16077
                      (.node 16075
                        (.node 16074
                          .leaf
                          .leaf)
                        (.node 16076
                          .leaf
                          .leaf))
                      (.node 16079
                        (.node 16078
                          .leaf
                          .leaf)
                        (.node 16080
                          .leaf
                          .leaf)))
                    (.node 16085
                      (.node 16083
                        (.node 16082
                          .leaf
                          .leaf)
                        (.node 16084
                          .leaf
                          .leaf))
                      (.node 16087
                        (.node 16086
                          .leaf
                          .leaf)
                        (.node 16088
                          .leaf
                          .leaf))))
                  (.node 16097
                    (.node 16093
                      (.node 16091
                        (.node 16090
                          .leaf
                          .leaf)
                        (.node 16092
                          .leaf
                          .leaf))
                      (.node 16095
                        (.node 16094
                          .leaf
                          .leaf)
                        (.node 16096
                          .leaf
                          .leaf)))
                    (.node 16101
                      (.node 16099
                        (.node 16098
                          .leaf
                          .leaf)
                        (.node 16100
                          .leaf
                          .leaf))
                      (.node 16103
                        (.node 16102
                          .leaf
                          .leaf)
                        (.node 16104
                          .leaf
                          .leaf)))))
                (.node 16121
                  (.node 16113
                    (.node 16109
                      (.node 16107
                        (.node 16106
                          .leaf
                          .leaf)
                        (.node 16108
                          .leaf
                          .leaf))
                      (.node 16111
                        (.node 16110
                          .leaf
                          .leaf)
                        (.node 16112
                          .leaf
                          .leaf)))
                    (.node 16117
                      (.node 16115
                        (.node 16114
                          .leaf
                          .leaf)
                        (.node 16116
                          .leaf
                          .leaf))
                      (.node 16119
                        (.node 16118
                          .leaf
                          .leaf)
                        (.node 16120
                          .leaf
                          .leaf))))
                  (.node 16129
                    (.node 16125
                      (.node 16123
                        (.node 16122
                          .leaf
                          .leaf)
                        (.node 16124
                          .leaf
                          .leaf))
                      (.node 16127
                        (.node 16126
                          .leaf
                          .leaf)
                        (.node 16128
                          .leaf
                          .leaf)))
                    (.node 16133
                      (.node 16131
                        (.node 16130
                          .leaf
                          .leaf)
                        (.node 16132
                          .leaf
                          .leaf))
                      (.node 16135
                        (.node 16134
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16168
                (.node 16152
                  (.node 16144
                    (.node 16140
                      (.node 16138
                        (.node 16137
                          .leaf
                          .leaf)
                        (.node 16139
                          .leaf
                          .leaf))
                      (.node 16142
                        (.node 16141
                          .leaf
                          .leaf)
                        (.node 16143
                          .leaf
                          .leaf)))
                    (.node 16148
                      (.node 16146
                        (.node 16145
                          .leaf
                          .leaf)
                        (.node 16147
                          .leaf
                          .leaf))
                      (.node 16150
                        (.node 16149
                          .leaf
                          .leaf)
                        (.node 16151
                          .leaf
                          .leaf))))
                  (.node 16160
                    (.node 16156
                      (.node 16154
                        (.node 16153
                          .leaf
                          .leaf)
                        (.node 16155
                          .leaf
                          .leaf))
                      (.node 16158
                        (.node 16157
                          .leaf
                          .leaf)
                        (.node 16159
                          .leaf
                          .leaf)))
                    (.node 16164
                      (.node 16162
                        (.node 16161
                          .leaf
                          .leaf)
                        (.node 16163
                          .leaf
                          .leaf))
                      (.node 16166
                        (.node 16165
                          .leaf
                          .leaf)
                        (.node 16167
                          .leaf
                          .leaf)))))
                (.node 16184
                  (.node 16176
                    (.node 16172
                      (.node 16170
                        (.node 16169
                          .leaf
                          .leaf)
                        (.node 16171
                          .leaf
                          .leaf))
                      (.node 16174
                        (.node 16173
                          .leaf
                          .leaf)
                        (.node 16175
                          .leaf
                          .leaf)))
                    (.node 16180
                      (.node 16178
                        (.node 16177
                          .leaf
                          .leaf)
                        (.node 16179
                          .leaf
                          .leaf))
                      (.node 16182
                        (.node 16181
                          .leaf
                          .leaf)
                        (.node 16183
                          .leaf
                          .leaf))))
                  (.node 16192
                    (.node 16188
                      (.node 16186
                        (.node 16185
                          .leaf
                          .leaf)
                        (.node 16187
                          .leaf
                          .leaf))
                      (.node 16190
                        (.node 16189
                          .leaf
                          .leaf)
                        (.node 16191
                          .leaf
                          .leaf)))
                    (.node 16196
                      (.node 16194
                        (.node 16193
                          .leaf
                          .leaf)
                        (.node 16195
                          .leaf
                          .leaf))
                      (.node 16198
                        (.node 16197
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 16325
            (.node 16262
              (.node 16231
                (.node 16215
                  (.node 16207
                    (.node 16203
                      (.node 16201
                        (.node 16200
                          .leaf
                          .leaf)
                        (.node 16202
                          .leaf
                          .leaf))
                      (.node 16205
                        (.node 16204
                          .leaf
                          .leaf)
                        (.node 16206
                          .leaf
                          .leaf)))
                    (.node 16211
                      (.node 16209
                        (.node 16208
                          .leaf
                          .leaf)
                        (.node 16210
                          .leaf
                          .leaf))
                      (.node 16213
                        (.node 16212
                          .leaf
                          .leaf)
                        (.node 16214
                          .leaf
                          .leaf))))
                  (.node 16223
                    (.node 16219
                      (.node 16217
                        (.node 16216
                          .leaf
                          .leaf)
                        (.node 16218
                          .leaf
                          .leaf))
                      (.node 16221
                        (.node 16220
                          .leaf
                          .leaf)
                        (.node 16222
                          .leaf
                          .leaf)))
                    (.node 16227
                      (.node 16225
                        (.node 16224
                          .leaf
                          .leaf)
                        (.node 16226
                          .leaf
                          .leaf))
                      (.node 16229
                        (.node 16228
                          .leaf
                          .leaf)
                        (.node 16230
                          .leaf
                          .leaf)))))
                (.node 16247
                  (.node 16239
                    (.node 16235
                      (.node 16233
                        (.node 16232
                          .leaf
                          .leaf)
                        (.node 16234
                          .leaf
                          .leaf))
                      (.node 16237
                        (.node 16236
                          .leaf
                          .leaf)
                        (.node 16238
                          .leaf
                          .leaf)))
                    (.node 16243
                      (.node 16241
                        (.node 16240
                          .leaf
                          .leaf)
                        (.node 16242
                          .leaf
                          .leaf))
                      (.node 16245
                        (.node 16244
                          .leaf
                          .leaf)
                        (.node 16246
                          .leaf
                          .leaf))))
                  (.node 16255
                    (.node 16251
                      (.node 16249
                        (.node 16248
                          .leaf
                          .leaf)
                        (.node 16250
                          .leaf
                          .leaf))
                      (.node 16253
                        (.node 16252
                          .leaf
                          .leaf)
                        (.node 16254
                          .leaf
                          .leaf)))
                    (.node 16259
                      (.node 16257
                        (.node 16256
                          .leaf
                          .leaf)
                        (.node 16258
                          .leaf
                          .leaf))
                      (.node 16261
                        (.node 16260
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16294
                (.node 16278
                  (.node 16270
                    (.node 16266
                      (.node 16264
                        (.node 16263
                          .leaf
                          .leaf)
                        (.node 16265
                          .leaf
                          .leaf))
                      (.node 16268
                        (.node 16267
                          .leaf
                          .leaf)
                        (.node 16269
                          .leaf
                          .leaf)))
                    (.node 16274
                      (.node 16272
                        (.node 16271
                          .leaf
                          .leaf)
                        (.node 16273
                          .leaf
                          .leaf))
                      (.node 16276
                        (.node 16275
                          .leaf
                          .leaf)
                        (.node 16277
                          .leaf
                          .leaf))))
                  (.node 16286
                    (.node 16282
                      (.node 16280
                        (.node 16279
                          .leaf
                          .leaf)
                        (.node 16281
                          .leaf
                          .leaf))
                      (.node 16284
                        (.node 16283
                          .leaf
                          .leaf)
                        (.node 16285
                          .leaf
                          .leaf)))
                    (.node 16290
                      (.node 16288
                        (.node 16287
                          .leaf
                          .leaf)
                        (.node 16289
                          .leaf
                          .leaf))
                      (.node 16292
                        (.node 16291
                          .leaf
                          .leaf)
                        (.node 16293
                          .leaf
                          .leaf)))))
                (.node 16310
                  (.node 16302
                    (.node 16298
                      (.node 16296
                        (.node 16295
                          .leaf
                          .leaf)
                        (.node 16297
                          .leaf
                          .leaf))
                      (.node 16300
                        (.node 16299
                          .leaf
                          .leaf)
                        (.node 16301
                          .leaf
                          .leaf)))
                    (.node 16306
                      (.node 16304
                        (.node 16303
                          .leaf
                          .leaf)
                        (.node 16305
                          .leaf
                          .leaf))
                      (.node 16308
                        (.node 16307
                          .leaf
                          .leaf)
                        (.node 16309
                          .leaf
                          .leaf))))
                  (.node 16318
                    (.node 16314
                      (.node 16312
                        (.node 16311
                          .leaf
                          .leaf)
                        (.node 16313
                          .leaf
                          .leaf))
                      (.node 16316
                        (.node 16315
                          .leaf
                          .leaf)
                        (.node 16317
                          .leaf
                          .leaf)))
                    (.node 16322
                      (.node 16320
                        (.node 16319
                          .leaf
                          .leaf)
                        (.node 16321
                          .leaf
                          .leaf))
                      (.node 16324
                        (.node 16323
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 16388
              (.node 16357
                (.node 16341
                  (.node 16333
                    (.node 16329
                      (.node 16327
                        (.node 16326
                          .leaf
                          .leaf)
                        (.node 16328
                          .leaf
                          .leaf))
                      (.node 16331
                        (.node 16330
                          .leaf
                          .leaf)
                        (.node 16332
                          .leaf
                          .leaf)))
                    (.node 16337
                      (.node 16335
                        (.node 16334
                          .leaf
                          .leaf)
                        (.node 16336
                          .leaf
                          .leaf))
                      (.node 16339
                        (.node 16338
                          .leaf
                          .leaf)
                        (.node 16340
                          .leaf
                          .leaf))))
                  (.node 16349
                    (.node 16345
                      (.node 16343
                        (.node 16342
                          .leaf
                          .leaf)
                        (.node 16344
                          .leaf
                          .leaf))
                      (.node 16347
                        (.node 16346
                          .leaf
                          .leaf)
                        (.node 16348
                          .leaf
                          .leaf)))
                    (.node 16353
                      (.node 16351
                        (.node 16350
                          .leaf
                          .leaf)
                        (.node 16352
                          .leaf
                          .leaf))
                      (.node 16355
                        (.node 16354
                          .leaf
                          .leaf)
                        (.node 16356
                          .leaf
                          .leaf)))))
                (.node 16373
                  (.node 16365
                    (.node 16361
                      (.node 16359
                        (.node 16358
                          .leaf
                          .leaf)
                        (.node 16360
                          .leaf
                          .leaf))
                      (.node 16363
                        (.node 16362
                          .leaf
                          .leaf)
                        (.node 16364
                          .leaf
                          .leaf)))
                    (.node 16369
                      (.node 16367
                        (.node 16366
                          .leaf
                          .leaf)
                        (.node 16368
                          .leaf
                          .leaf))
                      (.node 16371
                        (.node 16370
                          .leaf
                          .leaf)
                        (.node 16372
                          .leaf
                          .leaf))))
                  (.node 16381
                    (.node 16377
                      (.node 16375
                        (.node 16374
                          .leaf
                          .leaf)
                        (.node 16376
                          .leaf
                          .leaf))
                      (.node 16379
                        (.node 16378
                          .leaf
                          .leaf)
                        (.node 16380
                          .leaf
                          .leaf)))
                    (.node 16385
                      (.node 16383
                        (.node 16382
                          .leaf
                          .leaf)
                        (.node 16384
                          .leaf
                          .leaf))
                      (.node 16387
                        (.node 16386
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16420
                (.node 16404
                  (.node 16396
                    (.node 16392
                      (.node 16390
                        (.node 16389
                          .leaf
                          .leaf)
                        (.node 16391
                          .leaf
                          .leaf))
                      (.node 16394
                        (.node 16393
                          .leaf
                          .leaf)
                        (.node 16395
                          .leaf
                          .leaf)))
                    (.node 16400
                      (.node 16398
                        (.node 16397
                          .leaf
                          .leaf)
                        (.node 16399
                          .leaf
                          .leaf))
                      (.node 16402
                        (.node 16401
                          .leaf
                          .leaf)
                        (.node 16403
                          .leaf
                          .leaf))))
                  (.node 16412
                    (.node 16408
                      (.node 16406
                        (.node 16405
                          .leaf
                          .leaf)
                        (.node 16407
                          .leaf
                          .leaf))
                      (.node 16410
                        (.node 16409
                          .leaf
                          .leaf)
                        (.node 16411
                          .leaf
                          .leaf)))
                    (.node 16416
                      (.node 16414
                        (.node 16413
                          .leaf
                          .leaf)
                        (.node 16415
                          .leaf
                          .leaf))
                      (.node 16418
                        (.node 16417
                          .leaf
                          .leaf)
                        (.node 16419
                          .leaf
                          .leaf)))))
                (.node 16436
                  (.node 16428
                    (.node 16424
                      (.node 16422
                        (.node 16421
                          .leaf
                          .leaf)
                        (.node 16423
                          .leaf
                          .leaf))
                      (.node 16426
                        (.node 16425
                          .leaf
                          .leaf)
                        (.node 16427
                          .leaf
                          .leaf)))
                    (.node 16432
                      (.node 16430
                        (.node 16429
                          .leaf
                          .leaf)
                        (.node 16431
                          .leaf
                          .leaf))
                      (.node 16434
                        (.node 16433
                          .leaf
                          .leaf)
                        (.node 16435
                          .leaf
                          .leaf))))
                  (.node 16444
                    (.node 16440
                      (.node 16438
                        (.node 16437
                          .leaf
                          .leaf)
                        (.node 16439
                          .leaf
                          .leaf))
                      (.node 16442
                        (.node 16441
                          .leaf
                          .leaf)
                        (.node 16443
                          .leaf
                          .leaf)))
                    (.node 16448
                      (.node 16446
                        (.node 16445
                          .leaf
                          .leaf)
                        (.node 16447
                          .leaf
                          .leaf))
                      (.node 16450
                        (.node 16449
                          .leaf
                          .leaf)
                        .leaf))))))))
        (.node 16703
          (.node 16577
            (.node 16514
              (.node 16483
                (.node 16467
                  (.node 16459
                    (.node 16455
                      (.node 16453
                        (.node 16452
                          .leaf
                          .leaf)
                        (.node 16454
                          .leaf
                          .leaf))
                      (.node 16457
                        (.node 16456
                          .leaf
                          .leaf)
                        (.node 16458
                          .leaf
                          .leaf)))
                    (.node 16463
                      (.node 16461
                        (.node 16460
                          .leaf
                          .leaf)
                        (.node 16462
                          .leaf
                          .leaf))
                      (.node 16465
                        (.node 16464
                          .leaf
                          .leaf)
                        (.node 16466
                          .leaf
                          .leaf))))
                  (.node 16475
                    (.node 16471
                      (.node 16469
                        (.node 16468
                          .leaf
                          .leaf)
                        (.node 16470
                          .leaf
                          .leaf))
                      (.node 16473
                        (.node 16472
                          .leaf
                          .leaf)
                        (.node 16474
                          .leaf
                          .leaf)))
                    (.node 16479
                      (.node 16477
                        (.node 16476
                          .leaf
                          .leaf)
                        (.node 16478
                          .leaf
                          .leaf))
                      (.node 16481
                        (.node 16480
                          .leaf
                          .leaf)
                        (.node 16482
                          .leaf
                          .leaf)))))
                (.node 16499
                  (.node 16491
                    (.node 16487
                      (.node 16485
                        (.node 16484
                          .leaf
                          .leaf)
                        (.node 16486
                          .leaf
                          .leaf))
                      (.node 16489
                        (.node 16488
                          .leaf
                          .leaf)
                        (.node 16490
                          .leaf
                          .leaf)))
                    (.node 16495
                      (.node 16493
                        (.node 16492
                          .leaf
                          .leaf)
                        (.node 16494
                          .leaf
                          .leaf))
                      (.node 16497
                        (.node 16496
                          .leaf
                          .leaf)
                        (.node 16498
                          .leaf
                          .leaf))))
                  (.node 16507
                    (.node 16503
                      (.node 16501
                        (.node 16500
                          .leaf
                          .leaf)
                        (.node 16502
                          .leaf
                          .leaf))
                      (.node 16505
                        (.node 16504
                          .leaf
                          .leaf)
                        (.node 16506
                          .leaf
                          .leaf)))
                    (.node 16511
                      (.node 16509
                        (.node 16508
                          .leaf
                          .leaf)
                        (.node 16510
                          .leaf
                          .leaf))
                      (.node 16513
                        (.node 16512
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16546
                (.node 16530
                  (.node 16522
                    (.node 16518
                      (.node 16516
                        (.node 16515
                          .leaf
                          .leaf)
                        (.node 16517
                          .leaf
                          .leaf))
                      (.node 16520
                        (.node 16519
                          .leaf
                          .leaf)
                        (.node 16521
                          .leaf
                          .leaf)))
                    (.node 16526
                      (.node 16524
                        (.node 16523
                          .leaf
                          .leaf)
                        (.node 16525
                          .leaf
                          .leaf))
                      (.node 16528
                        (.node 16527
                          .leaf
                          .leaf)
                        (.node 16529
                          .leaf
                          .leaf))))
                  (.node 16538
                    (.node 16534
                      (.node 16532
                        (.node 16531
                          .leaf
                          .leaf)
                        (.node 16533
                          .leaf
                          .leaf))
                      (.node 16536
                        (.node 16535
                          .leaf
                          .leaf)
                        (.node 16537
                          .leaf
                          .leaf)))
                    (.node 16542
                      (.node 16540
                        (.node 16539
                          .leaf
                          .leaf)
                        (.node 16541
                          .leaf
                          .leaf))
                      (.node 16544
                        (.node 16543
                          .leaf
                          .leaf)
                        (.node 16545
                          .leaf
                          .leaf)))))
                (.node 16562
                  (.node 16554
                    (.node 16550
                      (.node 16548
                        (.node 16547
                          .leaf
                          .leaf)
                        (.node 16549
                          .leaf
                          .leaf))
                      (.node 16552
                        (.node 16551
                          .leaf
                          .leaf)
                        (.node 16553
                          .leaf
                          .leaf)))
                    (.node 16558
                      (.node 16556
                        (.node 16555
                          .leaf
                          .leaf)
                        (.node 16557
                          .leaf
                          .leaf))
                      (.node 16560
                        (.node 16559
                          .leaf
                          .leaf)
                        (.node 16561
                          .leaf
                          .leaf))))
                  (.node 16570
                    (.node 16566
                      (.node 16564
                        (.node 16563
                          .leaf
                          .leaf)
                        (.node 16565
                          .leaf
                          .leaf))
                      (.node 16568
                        (.node 16567
                          .leaf
                          .leaf)
                        (.node 16569
                          .leaf
                          .leaf)))
                    (.node 16574
                      (.node 16572
                        (.node 16571
                          .leaf
                          .leaf)
                        (.node 16573
                          .leaf
                          .leaf))
                      (.node 16576
                        (.node 16575
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 16640
              (.node 16609
                (.node 16593
                  (.node 16585
                    (.node 16581
                      (.node 16579
                        (.node 16578
                          .leaf
                          .leaf)
                        (.node 16580
                          .leaf
                          .leaf))
                      (.node 16583
                        (.node 16582
                          .leaf
                          .leaf)
                        (.node 16584
                          .leaf
                          .leaf)))
                    (.node 16589
                      (.node 16587
                        (.node 16586
                          .leaf
                          .leaf)
                        (.node 16588
                          .leaf
                          .leaf))
                      (.node 16591
                        (.node 16590
                          .leaf
                          .leaf)
                        (.node 16592
                          .leaf
                          .leaf))))
                  (.node 16601
                    (.node 16597
                      (.node 16595
                        (.node 16594
                          .leaf
                          .leaf)
                        (.node 16596
                          .leaf
                          .leaf))
                      (.node 16599
                        (.node 16598
                          .leaf
                          .leaf)
                        (.node 16600
                          .leaf
                          .leaf)))
                    (.node 16605
                      (.node 16603
                        (.node 16602
                          .leaf
                          .leaf)
                        (.node 16604
                          .leaf
                          .leaf))
                      (.node 16607
                        (.node 16606
                          .leaf
                          .leaf)
                        (.node 16608
                          .leaf
                          .leaf)))))
                (.node 16625
                  (.node 16617
                    (.node 16613
                      (.node 16611
                        (.node 16610
                          .leaf
                          .leaf)
                        (.node 16612
                          .leaf
                          .leaf))
                      (.node 16615
                        (.node 16614
                          .leaf
                          .leaf)
                        (.node 16616
                          .leaf
                          .leaf)))
                    (.node 16621
                      (.node 16619
                        (.node 16618
                          .leaf
                          .leaf)
                        (.node 16620
                          .leaf
                          .leaf))
                      (.node 16623
                        (.node 16622
                          .leaf
                          .leaf)
                        (.node 16624
                          .leaf
                          .leaf))))
                  (.node 16633
                    (.node 16629
                      (.node 16627
                        (.node 16626
                          .leaf
                          .leaf)
                        (.node 16628
                          .leaf
                          .leaf))
                      (.node 16631
                        (.node 16630
                          .leaf
                          .leaf)
                        (.node 16632
                          .leaf
                          .leaf)))
                    (.node 16637
                      (.node 16635
                        (.node 16634
                          .leaf
                          .leaf)
                        (.node 16636
                          .leaf
                          .leaf))
                      (.node 16639
                        (.node 16638
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16672
                (.node 16656
                  (.node 16648
                    (.node 16644
                      (.node 16642
                        (.node 16641
                          .leaf
                          .leaf)
                        (.node 16643
                          .leaf
                          .leaf))
                      (.node 16646
                        (.node 16645
                          .leaf
                          .leaf)
                        (.node 16647
                          .leaf
                          .leaf)))
                    (.node 16652
                      (.node 16650
                        (.node 16649
                          .leaf
                          .leaf)
                        (.node 16651
                          .leaf
                          .leaf))
                      (.node 16654
                        (.node 16653
                          .leaf
                          .leaf)
                        (.node 16655
                          .leaf
                          .leaf))))
                  (.node 16664
                    (.node 16660
                      (.node 16658
                        (.node 16657
                          .leaf
                          .leaf)
                        (.node 16659
                          .leaf
                          .leaf))
                      (.node 16662
                        (.node 16661
                          .leaf
                          .leaf)
                        (.node 16663
                          .leaf
                          .leaf)))
                    (.node 16668
                      (.node 16666
                        (.node 16665
                          .leaf
                          .leaf)
                        (.node 16667
                          .leaf
                          .leaf))
                      (.node 16670
                        (.node 16669
                          .leaf
                          .leaf)
                        (.node 16671
                          .leaf
                          .leaf)))))
                (.node 16688
                  (.node 16680
                    (.node 16676
                      (.node 16674
                        (.node 16673
                          .leaf
                          .leaf)
                        (.node 16675
                          .leaf
                          .leaf))
                      (.node 16678
                        (.node 16677
                          .leaf
                          .leaf)
                        (.node 16679
                          .leaf
                          .leaf)))
                    (.node 16684
                      (.node 16682
                        (.node 16681
                          .leaf
                          .leaf)
                        (.node 16683
                          .leaf
                          .leaf))
                      (.node 16686
                        (.node 16685
                          .leaf
                          .leaf)
                        (.node 16687
                          .leaf
                          .leaf))))
                  (.node 16696
                    (.node 16692
                      (.node 16690
                        (.node 16689
                          .leaf
                          .leaf)
                        (.node 16691
                          .leaf
                          .leaf))
                      (.node 16694
                        (.node 16693
                          .leaf
                          .leaf)
                        (.node 16695
                          .leaf
                          .leaf)))
                    (.node 16700
                      (.node 16698
                        (.node 16697
                          .leaf
                          .leaf)
                        (.node 16699
                          .leaf
                          .leaf))
                      (.node 16702
                        (.node 16701
                          .leaf
                          .leaf)
                        .leaf)))))))
          (.node 16829
            (.node 16766
              (.node 16735
                (.node 16719
                  (.node 16711
                    (.node 16707
                      (.node 16705
                        (.node 16704
                          .leaf
                          .leaf)
                        (.node 16706
                          .leaf
                          .leaf))
                      (.node 16709
                        (.node 16708
                          .leaf
                          .leaf)
                        (.node 16710
                          .leaf
                          .leaf)))
                    (.node 16715
                      (.node 16713
                        (.node 16712
                          .leaf
                          .leaf)
                        (.node 16714
                          .leaf
                          .leaf))
                      (.node 16717
                        (.node 16716
                          .leaf
                          .leaf)
                        (.node 16718
                          .leaf
                          .leaf))))
                  (.node 16727
                    (.node 16723
                      (.node 16721
                        (.node 16720
                          .leaf
                          .leaf)
                        (.node 16722
                          .leaf
                          .leaf))
                      (.node 16725
                        (.node 16724
                          .leaf
                          .leaf)
                        (.node 16726
                          .leaf
                          .leaf)))
                    (.node 16731
                      (.node 16729
                        (.node 16728
                          .leaf
                          .leaf)
                        (.node 16730
                          .leaf
                          .leaf))
                      (.node 16733
                        (.node 16732
                          .leaf
                          .leaf)
                        (.node 16734
                          .leaf
                          .leaf)))))
                (.node 16751
                  (.node 16743
                    (.node 16739
                      (.node 16737
                        (.node 16736
                          .leaf
                          .leaf)
                        (.node 16738
                          .leaf
                          .leaf))
                      (.node 16741
                        (.node 16740
                          .leaf
                          .leaf)
                        (.node 16742
                          .leaf
                          .leaf)))
                    (.node 16747
                      (.node 16745
                        (.node 16744
                          .leaf
                          .leaf)
                        (.node 16746
                          .leaf
                          .leaf))
                      (.node 16749
                        (.node 16748
                          .leaf
                          .leaf)
                        (.node 16750
                          .leaf
                          .leaf))))
                  (.node 16759
                    (.node 16755
                      (.node 16753
                        (.node 16752
                          .leaf
                          .leaf)
                        (.node 16754
                          .leaf
                          .leaf))
                      (.node 16757
                        (.node 16756
                          .leaf
                          .leaf)
                        (.node 16758
                          .leaf
                          .leaf)))
                    (.node 16763
                      (.node 16761
                        (.node 16760
                          .leaf
                          .leaf)
                        (.node 16762
                          .leaf
                          .leaf))
                      (.node 16765
                        (.node 16764
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16798
                (.node 16782
                  (.node 16774
                    (.node 16770
                      (.node 16768
                        (.node 16767
                          .leaf
                          .leaf)
                        (.node 16769
                          .leaf
                          .leaf))
                      (.node 16772
                        (.node 16771
                          .leaf
                          .leaf)
                        (.node 16773
                          .leaf
                          .leaf)))
                    (.node 16778
                      (.node 16776
                        (.node 16775
                          .leaf
                          .leaf)
                        (.node 16777
                          .leaf
                          .leaf))
                      (.node 16780
                        (.node 16779
                          .leaf
                          .leaf)
                        (.node 16781
                          .leaf
                          .leaf))))
                  (.node 16790
                    (.node 16786
                      (.node 16784
                        (.node 16783
                          .leaf
                          .leaf)
                        (.node 16785
                          .leaf
                          .leaf))
                      (.node 16788
                        (.node 16787
                          .leaf
                          .leaf)
                        (.node 16789
                          .leaf
                          .leaf)))
                    (.node 16794
                      (.node 16792
                        (.node 16791
                          .leaf
                          .leaf)
                        (.node 16793
                          .leaf
                          .leaf))
                      (.node 16796
                        (.node 16795
                          .leaf
                          .leaf)
                        (.node 16797
                          .leaf
                          .leaf)))))
                (.node 16814
                  (.node 16806
                    (.node 16802
                      (.node 16800
                        (.node 16799
                          .leaf
                          .leaf)
                        (.node 16801
                          .leaf
                          .leaf))
                      (.node 16804
                        (.node 16803
                          .leaf
                          .leaf)
                        (.node 16805
                          .leaf
                          .leaf)))
                    (.node 16810
                      (.node 16808
                        (.node 16807
                          .leaf
                          .leaf)
                        (.node 16809
                          .leaf
                          .leaf))
                      (.node 16812
                        (.node 16811
                          .leaf
                          .leaf)
                        (.node 16813
                          .leaf
                          .leaf))))
                  (.node 16822
                    (.node 16818
                      (.node 16816
                        (.node 16815
                          .leaf
                          .leaf)
                        (.node 16817
                          .leaf
                          .leaf))
                      (.node 16820
                        (.node 16819
                          .leaf
                          .leaf)
                        (.node 16821
                          .leaf
                          .leaf)))
                    (.node 16826
                      (.node 16824
                        (.node 16823
                          .leaf
                          .leaf)
                        (.node 16825
                          .leaf
                          .leaf))
                      (.node 16828
                        (.node 16827
                          .leaf
                          .leaf)
                        .leaf))))))
            (.node 16892
              (.node 16861
                (.node 16845
                  (.node 16837
                    (.node 16833
                      (.node 16831
                        (.node 16830
                          .leaf
                          .leaf)
                        (.node 16832
                          .leaf
                          .leaf))
                      (.node 16835
                        (.node 16834
                          .leaf
                          .leaf)
                        (.node 16836
                          .leaf
                          .leaf)))
                    (.node 16841
                      (.node 16839
                        (.node 16838
                          .leaf
                          .leaf)
                        (.node 16840
                          .leaf
                          .leaf))
                      (.node 16843
                        (.node 16842
                          .leaf
                          .leaf)
                        (.node 16844
                          .leaf
                          .leaf))))
                  (.node 16853
                    (.node 16849
                      (.node 16847
                        (.node 16846
                          .leaf
                          .leaf)
                        (.node 16848
                          .leaf
                          .leaf))
                      (.node 16851
                        (.node 16850
                          .leaf
                          .leaf)
                        (.node 16852
                          .leaf
                          .leaf)))
                    (.node 16857
                      (.node 16855
                        (.node 16854
                          .leaf
                          .leaf)
                        (.node 16856
                          .leaf
                          .leaf))
                      (.node 16859
                        (.node 16858
                          .leaf
                          .leaf)
                        (.node 16860
                          .leaf
                          .leaf)))))
                (.node 16877
                  (.node 16869
                    (.node 16865
                      (.node 16863
                        (.node 16862
                          .leaf
                          .leaf)
                        (.node 16864
                          .leaf
                          .leaf))
                      (.node 16867
                        (.node 16866
                          .leaf
                          .leaf)
                        (.node 16868
                          .leaf
                          .leaf)))
                    (.node 16873
                      (.node 16871
                        (.node 16870
                          .leaf
                          .leaf)
                        (.node 16872
                          .leaf
                          .leaf))
                      (.node 16875
                        (.node 16874
                          .leaf
                          .leaf)
                        (.node 16876
                          .leaf
                          .leaf))))
                  (.node 16885
                    (.node 16881
                      (.node 16879
                        (.node 16878
                          .leaf
                          .leaf)
                        (.node 16880
                          .leaf
                          .leaf))
                      (.node 16883
                        (.node 16882
                          .leaf
                          .leaf)
                        (.node 16884
                          .leaf
                          .leaf)))
                    (.node 16889
                      (.node 16887
                        (.node 16886
                          .leaf
                          .leaf)
                        (.node 16888
                          .leaf
                          .leaf))
                      (.node 16891
                        (.node 16890
                          .leaf
                          .leaf)
                        .leaf)))))
              (.node 16924
                (.node 16908
                  (.node 16900
                    (.node 16896
                      (.node 16894
                        (.node 16893
                          .leaf
                          .leaf)
                        (.node 16895
                          .leaf
                          .leaf))
                      (.node 16898
                        (.node 16897
                          .leaf
                          .leaf)
                        (.node 16899
                          .leaf
                          .leaf)))
                    (.node 16904
                      (.node 16902
                        (.node 16901
                          .leaf
                          .leaf)
                        (.node 16903
                          .leaf
                          .leaf))
                      (.node 16906
                        (.node 16905
                          .leaf
                          .leaf)
                        (.node 16907
                          .leaf
                          .leaf))))
                  (.node 16916
                    (.node 16912
                      (.node 16910
                        (.node 16909
                          .leaf
                          .leaf)
                        (.node 16911
                          .leaf
                          .leaf))
                      (.node 16914
                        (.node 16913
                          .leaf
                          .leaf)
                        (.node 16915
                          .leaf
                          .leaf)))
                    (.node 16920
                      (.node 16918
                        (.node 16917
                          .leaf
                          .leaf)
                        (.node 16919
                          .leaf
                          .leaf))
                      (.node 16922
                        (.node 16921
                          .leaf
                          .leaf)
                        (.node 16923
                          .leaf
                          .leaf)))))
                (.node 16940
                  (.node 16932
                    (.node 16928
                      (.node 16926
                        (.node 16925
                          .leaf
                          .leaf)
                        (.node 16927
                          .leaf
                          .leaf))
                      (.node 16930
                        (.node 16929
                          .leaf
                          .leaf)
                        (.node 16931
                          .leaf
                          .leaf)))
                    (.node 16936
                      (.node 16934
                        (.node 16933
                          .leaf
                          .leaf)
                        (.node 16935
                          .leaf
                          .leaf))
                      (.node 16938
                        (.node 16937
                          .leaf
                          .leaf)
                        (.node 16939
                          .leaf
                          .leaf))))
                  (.node 16948
                    (.node 16944
                      (.node 16942
                        (.node 16941
                          .leaf
                          .leaf)
                        (.node 16943
                          .leaf
                          .leaf))
                      (.node 16946
                        (.node 16945
                          .leaf
                          .leaf)
                        (.node 16947
                          .leaf
                          .leaf)))
                    (.node 16952
                      (.node 16950
                        (.node 16949
                          .leaf
                          .leaf)
                        (.node 16951
                          .leaf
                          .leaf))
                      (.node 16954
                        (.node 16953
                          .leaf
                          .leaf)
                        .leaf)))))))))))

private def group0 : List Nat := [66, 67, 69, 71, 74, 75, 77, 79, 82, 83, 85, 87, 90, 91, 93, 95, 98, 99, 101, 103, 106, 107, 109, 111, 114, 115, 117, 119, 122, 123, 125, 127, 129, 131, 133, 134, 135, 136, 137, 139, 140, 142, 143, 144, 145, 147, 149, 150, 151, 152, 153, 155, 156, 158, 159, 160, 161, 163, 164, 166, 167, 168, 169, 171]

private theorem group0_checked : checkRows compact restore database original group0 = true := by
  decide +kernel

private def group1 : List Nat := [172, 174, 175, 176, 179, 180, 182, 183, 184, 185, 187, 188, 190, 191, 192, 193, 194, 263, 264, 266, 270, 272, 274, 279, 280, 282, 286, 288, 290, 294, 296, 298, 302, 304, 306, 310, 312, 314, 318, 320, 322, 324, 521, 523, 524, 526, 529, 530, 532, 534, 537, 539, 540, 542, 545, 546, 548, 550, 553, 554, 556, 558, 561, 562]

private theorem group1_checked : checkRows compact restore database original group1 = true := by
  decide +kernel

private def group2 : List Nat := [564, 566, 569, 570, 572, 574, 577, 578, 580, 582, 584, 780, 782, 783, 784, 786, 787, 788, 790, 791, 792, 794, 795, 796, 798, 799, 800, 802, 803, 804, 806, 807, 808, 810, 811, 812, 814, 815, 816, 818, 819, 820, 822, 823, 824, 826, 827, 828, 831, 832, 834, 835, 836, 838, 839, 840, 842, 843, 844, 845, 847, 848, 849, 851]

private theorem group2_checked : checkRows compact restore database original group2 = true := by
  decide +kernel

private def group3 : List Nat := [852, 853, 855, 856, 857, 859, 860, 861, 863, 864, 865, 867, 868, 869, 871, 872, 873, 875, 876, 877, 880, 881, 884, 885, 887, 888, 889, 892, 893, 895, 896, 897, 900, 901, 903, 904, 905, 908, 909, 910, 912, 914, 916, 918, 920, 921, 922, 924, 926, 928, 929, 930, 932, 933, 934, 936, 937, 938, 940, 941, 942, 944, 945, 946]

private theorem group3_checked : checkRows compact restore database original group3 = true := by
  decide +kernel

private def group4 : List Nat := [949, 950, 952, 953, 954, 956, 957, 958, 960, 961, 962, 965, 966, 968, 969, 970, 973, 974, 975, 977, 978, 979, 981, 982, 983, 985, 986, 987, 989, 990, 991, 993, 994, 995, 997, 998, 999, 1001, 1002, 1003, 1005, 1006, 1007, 1009, 1010, 1011, 1014, 1015, 1017, 1018, 1019, 1022, 1023, 1025, 1026, 1027, 1030, 1031, 1033, 1034, 1035, 1038, 1039, 1040]

private theorem group4_checked : checkRows compact restore database original group4 = true := by
  decide +kernel

private def group5 : List Nat := [1042, 1043, 1044, 1046, 1047, 1048, 1050, 1051, 1052, 1054, 1055, 1056, 1058, 1059, 1060, 1062, 1063, 1064, 1066, 1067, 1068, 1070, 1071, 1072, 1074, 1075, 1076, 1078, 1079, 1080, 1082, 1083, 1084, 1086, 1087, 1088, 1090, 1091, 1092, 1095, 1096, 1098, 1099, 1100, 1103, 1104, 1105, 1107, 1108, 1109, 1111, 1112, 1113, 1115, 1116, 1117, 1119, 1120, 1121, 1123, 1124, 1125, 1127, 1128]

private theorem group5_checked : checkRows compact restore database original group5 = true := by
  decide +kernel

private def group6 : List Nat := [1129, 1131, 1132, 1133, 1135, 1136, 1137, 1139, 1140, 1141, 1143, 1144, 1145, 1147, 1148, 1149, 1151, 1152, 1153, 1155, 1156, 1157, 1159, 1160, 1161, 1164, 1165, 1168, 1169, 1170, 1172, 1173, 1174, 1176, 1177, 1178, 1180, 1181, 1182, 1184, 1185, 1186, 1188, 1189, 1190, 1192, 1193, 1194, 1196, 1197, 1198, 1200, 1201, 1202, 1204, 1205, 1206, 1208, 1209, 1210, 1212, 1213, 1214, 1216]

private theorem group6_checked : checkRows compact restore database original group6 = true := by
  decide +kernel

private def group7 : List Nat := [1217, 1218, 1220, 1221, 1222, 1224, 1225, 1226, 1228, 1229, 1230, 1232, 1233, 1234, 1235, 1237, 1238, 1239, 1241, 1242, 1243, 1245, 1247, 1249, 1250, 1251, 1253, 1254, 1255, 1257, 1258, 1259, 1261, 1263, 1265, 1266, 1267, 1269, 1270, 1271, 1274, 1275, 1277, 1279, 1282, 1283, 1285, 1286, 1287, 1290, 1291, 1293, 1294, 1295, 1298, 1299, 1300, 1304, 1308, 1310, 1312, 1316, 1320, 1324]

private theorem group7_checked : checkRows compact restore database original group7 = true := by
  decide +kernel

private def group8 : List Nat := [1326, 1328, 1332, 1336, 1340, 1342, 1344, 1348, 1352, 1356, 1359, 1360, 1364, 1365, 1367, 1368, 1369, 1371, 1372, 1373, 1375, 1376, 1377, 1379, 1380, 1381, 1383, 1384, 1385, 1387, 1388, 1389, 1391, 1392, 1393, 1395, 1396, 1397, 1399, 1400, 1401, 1403, 1404, 1405, 1407, 1408, 1409, 1411, 1412, 1413, 1415, 1416, 1417, 1419, 1420, 1421, 1423, 1424, 1425, 1428, 1429, 1430, 1432, 1433]

private theorem group8_checked : checkRows compact restore database original group8 = true := by
  decide +kernel

private def group9 : List Nat := [1434, 1436, 1437, 1438, 1440, 1441, 1442, 1444, 1445, 1446, 1448, 1449, 1450, 1452, 1453, 1454, 1456, 1457, 1458, 1460, 1461, 1462, 1464, 1465, 1466, 1468, 1469, 1470, 1472, 1473, 1474, 1476, 1477, 1478, 1480, 1481, 1482, 1485, 1486, 1488, 1489, 1490, 1492, 1493, 1494, 1495, 1497, 1498, 1499, 1501, 1502, 1503, 1505, 1506, 1507, 1509, 1510, 1511, 1513, 1514, 1515, 1517, 1518, 1519]

private theorem group9_checked : checkRows compact restore database original group9 = true := by
  decide +kernel

private def group10 : List Nat := [1521, 1522, 1523, 1525, 1526, 1527, 1529, 1530, 1531, 1533, 1534, 1535, 1537, 1538, 1539, 1541, 1542, 1543, 1545, 1546, 1547, 1550, 1551, 1553, 1554, 1555, 1558, 1559, 1560, 1562, 1564, 1566, 1567, 1568, 1570, 1571, 1572, 1574, 1575, 1576, 1578, 1579, 1580, 1582, 1583, 1584, 1586, 1587, 1588, 1590, 1591, 1592, 1594, 1595, 1596, 1598, 1599, 1600, 1602, 1603, 1604, 1606, 1607, 1608]

private theorem group10_checked : checkRows compact restore database original group10 = true := by
  decide +kernel

private def group11 : List Nat := [1610, 1611, 1612, 1614, 1615, 1616, 1618, 1619, 1620, 1622, 1623, 1624, 1625, 1628, 1629, 1632, 1633, 1635, 1636, 1637, 1640, 1641, 1644, 1645, 1648, 1649, 1651, 1652, 1653, 1656, 1657, 1660, 1661, 1664, 1665, 1667, 1668, 1669, 1672, 1673, 1676, 1677, 1680, 1681, 1683, 1684, 1685, 1688, 1689, 1690, 1692, 1694, 1698, 1700, 1702, 1706, 1709, 1710, 1714, 1717, 1718, 1722, 1724, 1726]

private theorem group11_checked : checkRows compact restore database original group11 = true := by
  decide +kernel

private def group12 : List Nat := [1730, 1732, 1734, 1738, 1740, 1742, 1746, 1748, 1750, 1754, 1755, 1757, 1758, 1759, 1761, 1762, 1763, 1765, 1767, 1769, 1770, 1771, 1773, 1774, 1775, 1777, 1778, 1779, 1781, 1782, 1783, 1785, 1786, 1787, 1789, 1790, 1791, 1793, 1794, 1795, 1797, 1798, 1799, 1801, 1802, 1803, 1805, 1806, 1807, 1809, 1810, 1811, 1813, 1814, 1815, 1818, 1819, 1820, 1822, 1824, 1826, 1828, 1830, 1832]

private theorem group12_checked : checkRows compact restore database original group12 = true := by
  decide +kernel

private def group13 : List Nat := [1834, 1835, 1836, 1838, 1840, 1842, 1843, 1844, 1846, 1848, 1850, 1851, 1852, 1854, 1856, 1858, 1859, 1860, 1862, 1863, 1864, 1866, 1867, 1868, 1870, 1872, 1874, 1875, 1876, 1878, 1880, 1882, 1883, 1884, 1885, 1889, 1893, 1897, 1901, 1905, 1909, 1913, 1917, 1921, 1925, 1929, 1933, 1937, 1941, 1945, 1949, 1950, 1952, 1954, 1956, 1957, 1958, 1960, 1961, 1962, 1964, 1965, 1966, 1968]

private theorem group13_checked : checkRows compact restore database original group13 = true := by
  decide +kernel

private def group14 : List Nat := [1969, 1970, 1972, 1973, 1974, 1976, 1977, 1978, 1980, 1981, 1982, 1984, 1985, 1986, 1988, 1989, 1990, 1992, 1993, 1994, 1996, 1997, 1998, 2000, 2001, 2002, 2004, 2005, 2006, 2008, 2009, 2010, 2012, 2013, 2014, 2015, 2019, 2023, 2026, 2027, 2031, 2035, 2039, 2041, 2043, 2047, 2051, 2055, 2057, 2059, 2063, 2067, 2071, 2073, 2075, 2079, 2080, 2082, 2083, 2084, 2086, 2087, 2088, 2090]

private theorem group14_checked : checkRows compact restore database original group14 = true := by
  decide +kernel

private def group15 : List Nat := [2091, 2092, 2094, 2095, 2096, 2098, 2099, 2100, 2102, 2103, 2104, 2106, 2107, 2108, 2110, 2111, 2112, 2114, 2115, 2116, 2118, 2119, 2120, 2122, 2123, 2124, 2126, 2127, 2128, 2130, 2131, 2132, 2134, 2135, 2136, 2138, 2139, 2140, 2143, 2144, 2145, 2147, 2148, 2149, 2151, 2152, 2153, 2155, 2156, 2157, 2159, 2160, 2161, 2163, 2164, 2165, 2167, 2168, 2169, 2171, 2172, 2173, 2175, 2176]

private theorem group15_checked : checkRows compact restore database original group15 = true := by
  decide +kernel

private def group16 : List Nat := [2177, 2179, 2180, 2181, 2183, 2184, 2185, 2187, 2188, 2189, 2191, 2192, 2193, 2195, 2196, 2197, 2199, 2200, 2201, 2203, 2204, 2205, 2208, 2209, 2210, 2212, 2213, 2214, 2216, 2217, 2218, 2220, 2221, 2222, 2224, 2225, 2226, 2228, 2229, 2230, 2232, 2233, 2234, 2236, 2237, 2238, 2240, 2241, 2242, 2244, 2245, 2246, 2248, 2249, 2250, 2252, 2253, 2254, 2257, 2258, 2260, 2261, 2262, 2264]

private theorem group16_checked : checkRows compact restore database original group16 = true := by
  decide +kernel

private def group17 : List Nat := [2265, 2266, 2268, 2269, 2270, 2272, 2273, 2274, 2275, 2279, 2283, 2287, 2291, 2295, 2299, 2303, 2307, 2311, 2315, 2319, 2323, 2327, 2331, 2335, 2339, 2340, 2341, 2342, 2343, 2344, 2345, 2346, 2347, 2348, 2349, 2350, 2351, 2352, 2353, 2354, 2355, 2356, 2357, 2358, 2359, 2360, 2361, 2362, 2363, 2364, 2365, 2366, 2367, 2368, 2369, 2370, 2371, 2372, 2373, 2374, 2375, 2376, 2377, 2378]

private theorem group17_checked : checkRows compact restore database original group17 = true := by
  decide +kernel

private def group18 : List Nat := [2379, 2380, 2381, 2382, 2383, 2384, 2385, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2394, 2395, 2396, 2397, 2398, 2399, 2400, 2401, 2402, 2403, 2404, 2405, 2406, 2443, 2483, 2523, 2524, 2566, 2603, 2604, 2605, 2606, 2763, 2765, 2806, 2843, 2844, 2845, 2846, 2874, 2875, 2876, 2882, 2883, 2885, 2886, 2926, 2954, 2955, 2956, 2966, 3003, 3005, 3006, 3047, 3048, 3049, 3050, 3051]

private theorem group18_checked : checkRows compact restore database original group18 = true := by
  decide +kernel

private def group19 : List Nat := [3052, 3053, 3054, 3055, 3056, 3157, 3158, 3231, 3277, 3357, 3387, 3429, 3434, 3436, 3480, 3511, 3514, 3594, 3601, 3606, 3637, 3687, 3703, 3783, 3784, 3785, 3786, 3787, 3788, 3789, 3790, 3791, 3792, 3793, 3794, 3795, 3796, 3797, 3798, 3836, 3837, 3839, 3843, 3845, 3852, 3853, 3854, 3855, 3856, 3858, 3859, 3860, 3861, 3862, 3863, 3864, 3866, 3867, 3868, 3869, 3870, 3875, 3876, 3877]

private theorem group19_checked : checkRows compact restore database original group19 = true := by
  decide +kernel

private def group20 : List Nat := [3878, 3879, 3892, 3915, 3917, 3919, 3935, 3952, 3954, 3956, 3958, 3960, 3962, 3964, 3966, 3968, 3970, 3972, 3974, 3976, 3978, 3980, 3982, 3984, 3986, 3988, 3990, 3992, 3994, 3996, 3998, 4000, 4002, 4004, 4006, 4008, 4010, 4012, 4014, 4015, 4016, 4017, 4018, 4019, 4020, 4021, 4022, 4023, 4024, 4025, 4026, 4027, 4028, 4029, 4030, 4035, 4036, 4037, 4038, 4039, 4040, 4041, 4042, 4043]

private theorem group20_checked : checkRows compact restore database original group20 = true := by
  decide +kernel

private def group21 : List Nat := [4045, 4047, 4049, 4050, 4051, 4052, 4053, 4054, 4055, 4056, 4057, 4058, 4061, 4065, 4066, 4076, 4078, 4080, 4082, 4092, 4094, 4096, 4098, 4108, 4110, 4112, 4124, 4126, 4128, 4138, 4139, 4140, 4146, 4147, 4148, 4149, 4150, 4151, 4167, 4184, 4186, 4188, 4190, 4192, 4194, 4196, 4198, 4200, 4202, 4204, 4206, 4208, 4210, 4212, 4214, 4236, 4247, 4248, 4249, 4250, 4251, 4252, 4253, 4254]

private theorem group21_checked : checkRows compact restore database original group21 = true := by
  decide +kernel

private def group22 : List Nat := [4255, 4256, 4257, 4258, 4259, 4260, 4261, 4262, 4268, 4269, 4270, 4272, 4273, 4274, 4277, 4278, 4281, 4282, 4300, 4308, 4310, 4312, 4314, 4316, 4320, 4324, 4326, 4328, 4330, 4332, 4340, 4342, 4346, 4348, 4356, 4358, 4360, 4370, 4371, 4372, 4379, 4380, 4381, 4382, 4383, 4399, 4416, 4418, 4420, 4422, 4424, 4426, 4428, 4430, 4432, 4436, 4440, 4444, 4448, 4456, 4464, 4466, 4468, 4470]

private theorem group22_checked : checkRows compact restore database original group22 = true := by
  decide +kernel

private def group23 : List Nat := [4472, 4474, 4476, 4478, 4479, 4480, 4481, 4482, 4483, 4484, 4485, 4486, 4487, 4488, 4489, 4490, 4491, 4492, 4493, 4494, 4501, 4502, 4505, 4506, 4509, 4513, 4514, 4536, 4540, 4544, 4556, 4558, 4562, 4564, 4572, 4574, 4576, 4578, 4580, 4584, 4588, 4590, 4592, 4594, 4602, 4603, 4604, 4613, 4614, 4615, 4631, 4648, 4650, 4652, 4654, 4656, 4658, 4660, 4662, 4664, 4666, 4668, 4670, 4672]

private theorem group23_checked : checkRows compact restore database original group23 = true := by
  decide +kernel

private def group24 : List Nat := [4674, 4676, 4678, 4680, 4682, 4684, 4686, 4688, 4690, 4692, 4694, 4696, 4698, 4700, 4702, 4704, 4706, 4708, 4710, 4711, 4712, 4713, 4714, 4715, 4716, 4717, 4718, 4719, 4720, 4721, 4722, 4723, 4724, 4725, 4726, 4764, 4768, 4772, 4776, 4780, 4782, 4784, 4796, 4800, 4802, 4804, 4808, 4814, 4816, 4824, 4843, 4846, 4847, 4855, 4895, 4973, 4974, 4975, 4976, 4977, 4978, 4979, 4980, 4989]

private theorem group24_checked : checkRows compact restore database original group24 = true := by
  decide +kernel

private def group25 : List Nat := [4990, 4991, 4993, 4994, 4997, 4998, 4999, 5001, 5002, 5003, 5004, 5005, 5006, 5007, 5009, 5010, 5011, 5012, 5014, 5015, 5017, 5018, 5019, 5020, 5022, 5030, 5031, 5032, 5033, 5034, 5035, 5052, 5057, 5060, 5061, 5064, 5065, 5066, 5067, 5068, 5069, 5072, 5073, 5074, 5080, 5081, 5082, 5093, 5094, 5096, 5097, 5098, 5099, 5107, 5147, 5225, 5226, 5227, 5228, 5229, 5230, 5231, 5232, 5241]

private theorem group25_checked : checkRows compact restore database original group25 = true := by
  decide +kernel

private def group26 : List Nat := [5242, 5243, 5245, 5249, 5250, 5251, 5253, 5254, 5255, 5256, 5258, 5261, 5262, 5263, 5264, 5266, 5269, 5270, 5271, 5272, 5274, 5282, 5283, 5284, 5304, 5308, 5309, 5312, 5316, 5317, 5319, 5320, 5324, 5325, 5328, 5332, 5333, 5334, 5345, 5347, 5348, 5349, 5350, 5351, 5359, 5399, 5493, 5494, 5495, 5497, 5499, 5501, 5502, 5503, 5504, 5505, 5506, 5507, 5508, 5509, 5511, 5513, 5514, 5515]

private theorem group26_checked : checkRows compact restore database original group26 = true := by
  decide +kernel

private def group27 : List Nat := [5516, 5517, 5519, 5521, 5522, 5523, 5524, 5534, 5535, 5536, 5537, 5538, 5539, 5562, 5568, 5569, 5571, 5572, 5576, 5577, 5578, 5580, 5584, 5585, 5586, 5598, 5600, 5601, 5602, 5603, 5611, 5651, 5745, 5746, 5747, 5748, 5749, 5750, 5752, 5753, 5754, 5755, 5756, 5757, 5758, 5759, 5760, 5762, 5763, 5764, 5767, 5770, 5771, 5772, 5786, 5787, 5788, 5789, 5790, 5791, 5808, 5814, 5816, 5817]

private theorem group27_checked : checkRows compact restore database original group27 = true := by
  decide +kernel

private def group28 : List Nat := [5818, 5819, 5820, 5821, 5824, 5825, 5826, 5827, 5830, 5833, 5834, 5838, 5849, 5850, 5852, 5853, 5855, 5863, 5903, 5919, 5921, 5923, 5925, 5927, 5929, 5931, 5933, 5935, 5939, 5941, 5943, 5947, 5951, 5955, 5959, 5963, 5965, 5968, 5969, 5970, 5972, 5975, 5977, 5978, 5979, 5980, 5981, 5982, 5983, 5984, 5985, 5986, 5987, 5988, 5998, 6002, 6004, 6006, 6010, 6012, 6014, 6018, 6020, 6022]

private theorem group28_checked : checkRows compact restore database original group28 = true := by
  decide +kernel

private def group29 : List Nat := [6026, 6028, 6031, 6032, 6033, 6038, 6039, 6040, 6041, 6042, 6043, 6065, 6073, 6081, 6089, 6101, 6104, 6105, 6106, 6107, 6115, 6155, 6193, 6199, 6203, 6207, 6209, 6211, 6215, 6217, 6228, 6230, 6231, 6232, 6233, 6234, 6235, 6236, 6237, 6238, 6239, 6240, 6250, 6256, 6258, 6260, 6262, 6264, 6270, 6272, 6278, 6280, 6283, 6284, 6285, 6290, 6292, 6293, 6294, 6295, 6325, 6327, 6333, 6341]

private theorem group29_checked : checkRows compact restore database original group29 = true := by
  decide +kernel

private def group30 : List Nat := [6356, 6357, 6358, 6359, 6367, 6407, 6423, 6425, 6427, 6429, 6439, 6445, 6447, 6449, 6451, 6453, 6455, 6457, 6459, 6461, 6463, 6465, 6467, 6469, 6471, 6479, 6480, 6481, 6482, 6483, 6502, 6510, 6512, 6518, 6520, 6526, 6528, 6542, 6543, 6544, 6567, 6573, 6575, 6577, 6579, 6581, 6583, 6585, 6589, 6591, 6593, 6605, 6606, 6608, 6609, 6610, 6611, 6619, 6659, 6703, 6705, 6707, 6711, 6713]

private theorem group30_checked : checkRows compact restore database original group30 = true := by
  decide +kernel

private def group31 : List Nat := [6715, 6719, 6721, 6734, 6735, 6736, 6739, 6740, 6743, 6744, 6754, 6758, 6760, 6762, 6766, 6768, 6770, 6774, 6776, 6778, 6782, 6784, 6794, 6795, 6796, 6797, 6798, 6799, 6821, 6837, 6845, 6858, 6862, 6863, 6871, 6911, 6927, 6928, 6929, 6931, 6932, 6933, 6935, 6936, 6937, 6939, 6940, 6941, 6943, 6951, 6953, 6955, 6957, 6959, 6961, 6963, 6965, 6967, 6969, 6971, 6973, 6975, 6979, 6983]

private theorem group31_checked : checkRows compact restore database original group31 = true := by
  decide +kernel

private def group32 : List Nat := [6984, 6985, 6986, 6987, 7006, 7014, 7018, 7022, 7026, 7030, 7046, 7047, 7048, 7049, 7050, 7051, 7071, 7073, 7077, 7079, 7083, 7085, 7087, 7089, 7093, 7095, 7097, 7109, 7110, 7112, 7113, 7114, 7115, 7123, 7163, 7195, 7203, 7205, 7207, 7209, 7211, 7213, 7215, 7217, 7219, 7221, 7223, 7225, 7235, 7236, 7237, 7238, 7239, 7274, 7282, 7303, 7325, 7329, 7331, 7335, 7337, 7339, 7341, 7345]

private theorem group32_checked : checkRows compact restore database original group32 = true := by
  decide +kernel

private def group33 : List Nat := [7347, 7349, 7362, 7364, 7365, 7366, 7367, 7371, 7391, 7497, 7499, 7500, 7508, 7513, 7514, 7516, 7525, 7528, 7529, 7531, 7535, 7539, 7543, 7544, 7545, 7546, 7555, 7561, 7562, 7565, 7566, 7569, 7570, 7573, 7574, 7575, 7576, 7591, 7595, 7604, 7605, 7607, 7611, 7631, 7735, 7736, 7737, 7739, 7740, 7741, 7742, 7743, 7745, 7753, 7754, 7755, 7768, 7771, 7777, 7779, 7780, 7783, 7784, 7786]

private theorem group33_checked : checkRows compact restore database original group33 = true := by
  decide +kernel

private def group34 : List Nat := [7795, 7801, 7802, 7805, 7806, 7809, 7810, 7813, 7814, 7815, 7816, 7831, 7832, 7835, 7839, 7844, 7845, 7846, 7847, 7851, 7871, 7976, 7979, 7980, 7981, 7984, 7989, 7993, 7994, 7995, 7996, 8005, 8008, 8009, 8010, 8018, 8020, 8023, 8024, 8026, 8035, 8053, 8066, 8069, 8070, 8073, 8074, 8075, 8083, 8084, 8085, 8087, 8091, 8111, 8215, 8216, 8217, 8219, 8221, 8223, 8225, 8233, 8234, 8235]

private theorem group34_checked : checkRows compact restore database original group34 = true := by
  decide +kernel

private def group35 : List Nat := [8251, 8252, 8256, 8257, 8259, 8260, 8264, 8265, 8266, 8275, 8279, 8281, 8282, 8285, 8286, 8293, 8294, 8295, 8307, 8319, 8323, 8326, 8327, 8331, 8351, 8456, 8459, 8461, 8469, 8473, 8474, 8476, 8485, 8489, 8490, 8503, 8504, 8515, 8519, 8523, 8533, 8534, 8535, 8547, 8549, 8550, 8553, 8554, 8557, 8559, 8563, 8564, 8565, 8566, 8567, 8571, 8591, 8695, 8696, 8697, 8699, 8701, 8703, 8705]

private theorem group35_checked : checkRows compact restore database original group35 = true := by
  decide +kernel

private def group36 : List Nat := [8713, 8714, 8715, 8725, 8729, 8730, 8731, 8739, 8743, 8744, 8746, 8767, 8776, 8787, 8789, 8790, 8792, 8794, 8797, 8798, 8799, 8803, 8804, 8805, 8806, 8807, 8811, 8831, 8852, 8858, 8860, 8864, 8866, 8876, 8880, 8882, 8886, 8890, 8893, 8894, 8895, 8896, 8908, 8920, 8923, 8926, 8927, 8928, 8929, 8930, 8936, 8942, 8946, 8950, 8951, 8953, 8954, 8955, 8956, 8972, 8976, 8980, 8984, 8985]

private theorem group36_checked : checkRows compact restore database original group36 = true := by
  decide +kernel

private def group37 : List Nat := [8986, 9002, 9006, 9014, 9015, 9047, 9051, 9071, 9086, 9090, 9103, 9104, 9116, 9120, 9124, 9133, 9134, 9135, 9148, 9150, 9154, 9158, 9160, 9163, 9164, 9165, 9166, 9176, 9193, 9210, 9212, 9214, 9216, 9218, 9220, 9224, 9225, 9226, 9270, 9274, 9284, 9285, 9287, 9291, 9311, 9326, 9330, 9332, 9340, 9343, 9344, 9346, 9368, 9376, 9388, 9390, 9398, 9400, 9403, 9404, 9406, 9416, 9433, 9450]

private theorem group37_checked : checkRows compact restore database original group37 = true := by
  decide +kernel

private def group38 : List Nat := [9452, 9454, 9456, 9458, 9460, 9464, 9465, 9466, 9510, 9512, 9514, 9518, 9524, 9525, 9526, 9527, 9531, 9551, 9566, 9570, 9572, 9583, 9584, 9608, 9616, 9630, 9632, 9636, 9638, 9640, 9644, 9645, 9646, 9656, 9660, 9664, 9673, 9674, 9675, 9690, 9692, 9694, 9696, 9698, 9704, 9705, 9706, 9746, 9758, 9763, 9766, 9767, 9768, 9769, 9770, 9771, 9772, 9773, 9774, 9775, 9776, 9777, 9778, 9779]

private theorem group38_checked : checkRows compact restore database original group38 = true := by
  decide +kernel

private def group39 : List Nat := [9780, 9781, 9783, 9784, 9785, 9786, 9787, 9788, 9789, 9790, 9791, 9792, 9793, 9794, 9795, 9796, 9799, 9802, 9803, 9804, 9900, 9901, 9902, 9903, 9904, 9905, 9906, 9907, 9908, 9909, 9922, 9923, 9926, 9927, 9928, 9930, 9931, 9932, 9934, 9935, 9952, 9953, 9954, 9955, 9956, 9957, 9958, 9959, 9960, 9961, 9962, 9963, 9964, 9965, 9966, 9967, 9970, 9971, 9974, 9975, 9976, 9978, 9979, 9982]

private theorem group39_checked : checkRows compact restore database original group39 = true := by
  decide +kernel

private def group40 : List Nat := [9983, 9984, 9985, 9987, 9988, 9989, 9990, 9991, 9992, 9993, 9994, 9995, 9996, 9997, 9998, 9999, 10000, 10001, 10002, 10003, 10004, 10005, 10006, 10007, 10008, 10009, 10010, 10011, 10012, 10013, 10014, 10015, 10020, 10024, 10032, 10034, 10035, 10036, 10061, 10063, 10073, 10075, 10079, 10081, 10083, 10085, 10087, 10089, 10091, 10093, 10095, 10097, 10099, 10101, 10103, 10105, 10107, 10109, 10111, 10113, 10115, 10117, 10119, 10121]

private theorem group40_checked : checkRows compact restore database original group40 = true := by
  decide +kernel

private def group41 : List Nat := [10123, 10125, 10127, 10129, 10131, 10132, 10133, 10134, 10135, 10136, 10137, 10138, 10139, 10140, 10141, 10153, 10155, 10157, 10159, 10161, 10163, 10165, 10167, 10169, 10171, 10173, 10175, 10177, 10179, 10181, 10183, 10184, 10186, 10188, 10189, 10190, 10191, 10192, 10194, 10196, 10198, 10201, 10203, 10205, 10207, 10209, 10211, 10213, 10215, 10217, 10219, 10221, 10223, 10225, 10227, 10229, 10231, 10233, 10235, 10237, 10239, 10241, 10243, 10245]

private theorem group41_checked : checkRows compact restore database original group41 = true := by
  decide +kernel

private def group42 : List Nat := [10247, 10248, 10251, 10252, 10255, 10257, 10258, 10263, 10268, 10291, 10307, 10323, 10364, 10365, 10366, 10367, 10368, 10369, 10370, 10371, 10372, 10373, 10500, 10596, 10597, 10598, 10599, 10600, 10601, 10602, 10603, 10604, 10605, 10732, 10828, 10829, 10830, 10831, 10832, 10833, 10834, 10835, 10836, 10837, 10867, 10871, 10875, 10879, 10897, 10899, 10901, 10903, 10905, 10907, 10909, 10911, 10929, 10931, 10933, 10935, 10937, 10939, 10941, 10943]

private theorem group42_checked : checkRows compact restore database original group42 = true := by
  decide +kernel

private def group43 : List Nat := [10964, 10972, 10973, 10974, 10975, 10976, 10977, 10978, 10979, 10980, 10981, 10982, 10983, 10984, 10985, 10986, 10987, 11012, 11013, 11014, 11015, 11016, 11090, 11091, 11092, 11093, 11094, 11095, 11096, 11097, 11098, 11099, 11100, 11101, 11102, 11103, 11104, 11105, 11114, 11115, 11116, 11117, 11118, 11119, 11120, 11121, 11122, 11123, 11124, 11125, 11126, 11127, 11128, 11129, 11130, 11131, 11132, 11133, 11134, 11135, 11136, 11137, 11138, 11140]

private theorem group43_checked : checkRows compact restore database original group43 = true := by
  decide +kernel

private def group44 : List Nat := [11141, 11142, 11144, 11145, 11151, 11152, 11153, 11154, 11155, 11156, 11157, 11158, 11159, 11160, 11161, 11162, 11163, 11164, 11165, 11166, 11167, 11168, 11169, 11170, 11171, 11172, 11173, 11174, 11175, 11176, 11177, 11178, 11179, 11180, 11181, 11182, 11183, 11184, 11185, 11186, 11187, 11188, 11189, 11190, 11191, 11192, 11193, 11194, 11195, 11196, 11197, 11198, 11199, 11200, 11201, 11203, 11205, 11207, 11209, 11213, 11214, 11215, 11216, 11264]

private theorem group44_checked : checkRows compact restore database original group44 = true := by
  decide +kernel

private def group45 : List Nat := [11265, 11266, 11267, 11268, 11350, 11351, 11352, 11353, 11354, 11355, 11356, 11357, 11366, 11367, 11368, 11369, 11370, 11371, 11372, 11373, 11468, 11516, 11517, 11518, 11519, 11520, 11720, 11768, 11769, 11770, 11771, 11772, 11972, 12020, 12021, 12022, 12023, 12024, 12224, 12272, 12273, 12274, 12275, 12276, 12476, 12524, 12525, 12526, 12527, 12528, 12728, 12776, 12777, 12778, 12779, 12780, 12980, 13028, 13029, 13030, 13031, 13032, 13232, 13280]

private theorem group45_checked : checkRows compact restore database original group45 = true := by
  decide +kernel

private def group46 : List Nat := [13281, 13282, 13283, 13284, 13484, 13508, 13724, 13748, 13964, 13988, 14204, 14228, 14444, 14468, 14684, 14708, 14924, 14948, 15164, 15188, 15404, 15428, 15644, 15668, 15884, 15885, 15886, 15887, 15888, 15889, 15890, 15891, 15892, 15893, 15894, 15895, 15896, 15897, 15898, 15899, 15900, 15901, 15902, 15903, 15904, 15905, 15906, 15907, 15908, 15909, 15910, 15911, 15912, 15913, 15914, 15915, 15916, 15917, 15918, 15919, 15920, 15921, 15923, 15931]

private theorem group46_checked : checkRows compact restore database original group46 = true := by
  decide +kernel

private def group47 : List Nat := [15932, 15933, 15934, 15935, 15936, 15937, 15938, 15939, 15940, 15941, 15942, 15943, 15944, 15945, 15946, 15947, 15948, 15949, 15950, 15951, 15952, 15953, 15954, 15955, 15956, 15957, 15958, 15959, 15960, 15961, 15962, 15963, 15964, 15965, 15966, 15967, 15968, 15969, 15970, 15971, 15972, 15973, 15974, 15975, 15976, 15977, 15978, 15979, 15980, 15981, 15982, 15983, 15984, 15985, 15986, 15987, 15988, 15989, 15990, 15991, 15992, 15993, 15994, 15995]

private theorem group47_checked : checkRows compact restore database original group47 = true := by
  decide +kernel

private def group48 : List Nat := [15996, 15997, 15998, 15999, 16000, 16001, 16002, 16003, 16004, 16005, 16006, 16007, 16008, 16009, 16010, 16011, 16012, 16013, 16014, 16015, 16016, 16017, 16018, 16019, 16020, 16021, 16022, 16023, 16024, 16025, 16026, 16027, 16028, 16029, 16030, 16031, 16032, 16033, 16034, 16035, 16036, 16037, 16038, 16039, 16040, 16041, 16042, 16043, 16044, 16045, 16046, 16047, 16048, 16049, 16050, 16051, 16052, 16053, 16054, 16055, 16056, 16057, 16058, 16059]

private theorem group48_checked : checkRows compact restore database original group48 = true := by
  decide +kernel

private def group49 : List Nat := [16060, 16061, 16062, 16063, 16064, 16065, 16066, 16067, 16068, 16069, 16070, 16071, 16072, 16073, 16074, 16075, 16076, 16077, 16078, 16079, 16080, 16081, 16082, 16083, 16084, 16085, 16086, 16087, 16088, 16089, 16090, 16091, 16092, 16093, 16094, 16095, 16096, 16097, 16098, 16099, 16100, 16101, 16102, 16103, 16104, 16105, 16106, 16107, 16108, 16109, 16110, 16111, 16112, 16113, 16114, 16115, 16116, 16117, 16118, 16119, 16120, 16121, 16122, 16123]

private theorem group49_checked : checkRows compact restore database original group49 = true := by
  decide +kernel

private def group50 : List Nat := [16124, 16125, 16126, 16127, 16128, 16129, 16130, 16131, 16132, 16133, 16134, 16135, 16136, 16137, 16138, 16139, 16140, 16141, 16142, 16143, 16144, 16145, 16146, 16147, 16148, 16149, 16150, 16151, 16152, 16153, 16154, 16155, 16156, 16157, 16158, 16159, 16160, 16161, 16162, 16163, 16164, 16165, 16166, 16167, 16168, 16169, 16170, 16171, 16172, 16173, 16174, 16175, 16176, 16177, 16178, 16179, 16180, 16181, 16182, 16183, 16184, 16185, 16186, 16187]

private theorem group50_checked : checkRows compact restore database original group50 = true := by
  decide +kernel

private def group51 : List Nat := [16188, 16189, 16190, 16191, 16192, 16193, 16194, 16195, 16196, 16197, 16198, 16199, 16200, 16201, 16202, 16203, 16204, 16205, 16206, 16207, 16208, 16209, 16210, 16211, 16212, 16213, 16214, 16215, 16216, 16217, 16218, 16219, 16220, 16221, 16222, 16223, 16224, 16225, 16226, 16227, 16228, 16229, 16230, 16231, 16232, 16233, 16234, 16235, 16236, 16237, 16238, 16239, 16240, 16241, 16242, 16243, 16244, 16245, 16246, 16247, 16248, 16249, 16250, 16251]

private theorem group51_checked : checkRows compact restore database original group51 = true := by
  decide +kernel

private def group52 : List Nat := [16252, 16253, 16254, 16255, 16256, 16257, 16258, 16259, 16260, 16261, 16262, 16263, 16264, 16265, 16266, 16267, 16268, 16269, 16270, 16271, 16272, 16273, 16274, 16275, 16276, 16277, 16278, 16279, 16280, 16281, 16282, 16283, 16284, 16285, 16286, 16287, 16288, 16289, 16290, 16291, 16292, 16293, 16294, 16295, 16296, 16297, 16298, 16299, 16300, 16301, 16302, 16303, 16304, 16305, 16306, 16307, 16308, 16309, 16310, 16311, 16312, 16313, 16314, 16315]

private theorem group52_checked : checkRows compact restore database original group52 = true := by
  decide +kernel

private def group53 : List Nat := [16316, 16317, 16318, 16319, 16320, 16321, 16322, 16323, 16324, 16325, 16326, 16327, 16328, 16329, 16330, 16331, 16332, 16333, 16334, 16335, 16336, 16337, 16338, 16339, 16340, 16341, 16342, 16343, 16344, 16345, 16346, 16347, 16348, 16349, 16350, 16351, 16352, 16353, 16354, 16355, 16356, 16357, 16358, 16359, 16360, 16361, 16362, 16363, 16364, 16365, 16366, 16367, 16368, 16369, 16370, 16371, 16372, 16373, 16374, 16375, 16376, 16377, 16378, 16379]

private theorem group53_checked : checkRows compact restore database original group53 = true := by
  decide +kernel

private def group54 : List Nat := [16380, 16381, 16382, 16383, 16384, 16385, 16386, 16387, 16388, 16389, 16390, 16391, 16392, 16393, 16394, 16395, 16396, 16397, 16398, 16399, 16400, 16401, 16402, 16403, 16404, 16405, 16406, 16407, 16408, 16409, 16410, 16411, 16412, 16413, 16414, 16415, 16416, 16417, 16418, 16419, 16420, 16421, 16422, 16423, 16424, 16425, 16426, 16427, 16428, 16429, 16430, 16431, 16432, 16433, 16434, 16435, 16436, 16437, 16438, 16439, 16440, 16441, 16442, 16443]

private theorem group54_checked : checkRows compact restore database original group54 = true := by
  decide +kernel

private def group55 : List Nat := [16444, 16445, 16446, 16447, 16448, 16449, 16450, 16451, 16452, 16453, 16454, 16455, 16456, 16457, 16458, 16459, 16460, 16461, 16462, 16463, 16464, 16465, 16466, 16467, 16468, 16469, 16470, 16471, 16472, 16473, 16474, 16475, 16476, 16477, 16478, 16479, 16480, 16481, 16482, 16483, 16484, 16485, 16486, 16487, 16488, 16489, 16490, 16491, 16492, 16493, 16494, 16495, 16496, 16497, 16498, 16499, 16500, 16501, 16502, 16503, 16504, 16505, 16506, 16507]

private theorem group55_checked : checkRows compact restore database original group55 = true := by
  decide +kernel

private def group56 : List Nat := [16508, 16509, 16510, 16511, 16512, 16513, 16514, 16515, 16516, 16517, 16518, 16519, 16520, 16521, 16522, 16523, 16524, 16525, 16526, 16527, 16528, 16529, 16530, 16531, 16532, 16533, 16534, 16535, 16536, 16537, 16538, 16539, 16540, 16541, 16542, 16543, 16544, 16545, 16546, 16547, 16548, 16549, 16550, 16551, 16552, 16553, 16554, 16555, 16556, 16557, 16558, 16559, 16560, 16561, 16562, 16563, 16564, 16565, 16566, 16567, 16568, 16569, 16570, 16571]

private theorem group56_checked : checkRows compact restore database original group56 = true := by
  decide +kernel

private def group57 : List Nat := [16572, 16573, 16574, 16575, 16576, 16577, 16578, 16579, 16580, 16581, 16582, 16583, 16584, 16585, 16586, 16587, 16588, 16589, 16590, 16591, 16592, 16593, 16594, 16595, 16596, 16597, 16598, 16599, 16600, 16601, 16602, 16603, 16604, 16605, 16606, 16607, 16608, 16609, 16610, 16611, 16612, 16613, 16614, 16615, 16616, 16617, 16618, 16619, 16620, 16621, 16622, 16623, 16624, 16625, 16626, 16627, 16628, 16629, 16630, 16631, 16632, 16633, 16634, 16635]

private theorem group57_checked : checkRows compact restore database original group57 = true := by
  decide +kernel

private def group58 : List Nat := [16636, 16637, 16638, 16639, 16640, 16641, 16642, 16643, 16644, 16645, 16646, 16647, 16648, 16649, 16650, 16651, 16652, 16653, 16654, 16655, 16656, 16657, 16658, 16659, 16660, 16661, 16662, 16663, 16664, 16665, 16666, 16667, 16668, 16669, 16670, 16671, 16672, 16673, 16674, 16675, 16676, 16677, 16678, 16679, 16680, 16681, 16682, 16683, 16684, 16685, 16686, 16687, 16688, 16689, 16690, 16691, 16692, 16693, 16694, 16695, 16696, 16697, 16698, 16699]

private theorem group58_checked : checkRows compact restore database original group58 = true := by
  decide +kernel

private def group59 : List Nat := [16700, 16701, 16702, 16703, 16704, 16705, 16706, 16707, 16708, 16709, 16710, 16711, 16712, 16713, 16714, 16715, 16716, 16717, 16718, 16719, 16720, 16721, 16722, 16723, 16724, 16725, 16726, 16727, 16728, 16729, 16730, 16731, 16732, 16733, 16734, 16735, 16736, 16737, 16738, 16739, 16740, 16741, 16742, 16743, 16744, 16745, 16746, 16747, 16748, 16749, 16750, 16751, 16752, 16753, 16754, 16755, 16756, 16757, 16758, 16759, 16760, 16761, 16762, 16763]

private theorem group59_checked : checkRows compact restore database original group59 = true := by
  decide +kernel

private def group60 : List Nat := [16764, 16765, 16766, 16767, 16768, 16769, 16770, 16771, 16772, 16773, 16774, 16775, 16776, 16777, 16778, 16779, 16780, 16781, 16782, 16783, 16784, 16785, 16786, 16787, 16788, 16789, 16790, 16791, 16792, 16793, 16794, 16795, 16796, 16797, 16798, 16799, 16800, 16801, 16802, 16803, 16804, 16805, 16806, 16807, 16808, 16809, 16810, 16811, 16812, 16813, 16814, 16815, 16816, 16817, 16818, 16819, 16820, 16821, 16822, 16823, 16824, 16825, 16826, 16827]

private theorem group60_checked : checkRows compact restore database original group60 = true := by
  decide +kernel

private def group61 : List Nat := [16828, 16829, 16830, 16831, 16832, 16833, 16834, 16835, 16836, 16837, 16838, 16839, 16840, 16841, 16842, 16843, 16844, 16845, 16846, 16847, 16848, 16849, 16850, 16851, 16852, 16853, 16854, 16855, 16856, 16857, 16858, 16859, 16860, 16861, 16862, 16863, 16864, 16865, 16866, 16867, 16868, 16869, 16870, 16871, 16872, 16873, 16874, 16875, 16876, 16877, 16878, 16879, 16880, 16881, 16882, 16883, 16884, 16885, 16886, 16887, 16888, 16889, 16890, 16891]

private theorem group61_checked : checkRows compact restore database original group61 = true := by
  decide +kernel

private def group62 : List Nat := [16892, 16893, 16894, 16895, 16896, 16897, 16898, 16899, 16900, 16901, 16902, 16903, 16904, 16905, 16906, 16907, 16908, 16909, 16910, 16911, 16912, 16913, 16914, 16915, 16916, 16917, 16918, 16919, 16920, 16921, 16922, 16923, 16924, 16925, 16926, 16927, 16928, 16929, 16930, 16931, 16932, 16933, 16934, 16935, 16936, 16937, 16938, 16939, 16940, 16941, 16942, 16943, 16944, 16945, 16946, 16947, 16948, 16949, 16950, 16951, 16952, 16953, 16954]

private theorem group62_checked : checkRows compact restore database original group62 = true := by
  decide +kernel

private def groups : List (List Nat) := [group0, group1, group2, group3, group4, group5, group6, group7, group8, group9, group10, group11, group12, group13, group14, group15, group16, group17, group18, group19, group20, group21, group22, group23, group24, group25, group26, group27, group28, group29, group30, group31, group32, group33, group34, group35, group36, group37, group38, group39, group40, group41, group42, group43, group44, group45, group46, group47, group48, group49, group50, group51, group52, group53, group54, group55, group56, group57, group58, group59, group60, group61, group62]

private theorem sameKeys : groups.flatten = index.keys := by decide +kernel

theorem checked_coverage : covered index first steps = true := by decide +kernel

private theorem checked_groups : checkRowGroups compact restore database original groups = true := by
  simp only [checkRowGroups, groups, List.all_cons, List.all_nil, group0_checked, group1_checked, group2_checked, group3_checked, group4_checked, group5_checked, group6_checked, group7_checked, group8_checked, group9_checked, group10_checked, group11_checked, group12_checked, group13_checked, group14_checked, group15_checked, group16_checked, group17_checked, group18_checked, group19_checked, group20_checked, group21_checked, group22_checked, group23_checked, group24_checked, group25_checked, group26_checked, group27_checked, group28_checked, group29_checked, group30_checked, group31_checked, group32_checked, group33_checked, group34_checked, group35_checked, group36_checked, group37_checked, group38_checked, group39_checked, group40_checked, group41_checked, group42_checked, group43_checked, group44_checked, group45_checked, group46_checked, group47_checked, group48_checked, group49_checked, group50_checked, group51_checked, group52_checked, group53_checked, group54_checked, group55_checked, group56_checked, group57_checked, group58_checked, group59_checked, group60_checked, group61_checked, group62_checked, Bool.true_and]

theorem checked_alignment : Advances original first (first + steps.length) :=
  indexedChunk_advances checked checked_coverage sameKeys checked_groups

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix.checked_alignment
