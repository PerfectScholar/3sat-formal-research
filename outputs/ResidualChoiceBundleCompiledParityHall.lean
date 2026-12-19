import ResidualChoiceBundleCompiledParityMarks
import ResidualChoiceHallRankedTables

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallProbe.Ranked (ordinary checkTrace)

private def assigned : Array (Option Nat) :=
  #[some 1,some 3,some 38,some 5,some 7,some 56,some 9,some 11,some 134,some 13,
   some 15,some 398,some 17,some 19,some 978,some 21,some 23,some 2058,some 25,some 27,
   some 3882,some 29,some 31,some 6738,some 33,some 35,some 10964,some 37,some 39,some 16940,
   some 41,some 43,some 25100,some 45,some 47,some 35924,some 49,some 51,some 49940,some 53,
   some 55,some 67724,some 57,some 59,some 89900,some 61,some 63,some 117140,some 4,some 65,
   some 67,some 10,some 69,some 71,some 74,some 73,some 75,some 290,some 77,some 79,
   some 802,some 81,some 83,some 1802,some 85,some 87,some 3530,some 89,some 91,some 6274,
   some 93,some 95,some 14,some 97,some 99,some 22,some 101,some 103,some 102,some 105,
   some 107,some 342,some 109,some 111,some 10372,some 113,some 115,some 16204,some 117,some 119,
   some 24204,some 121,some 123,some 34852,some 125,some 127,some 129,some 131,none,some 133,
   some 135,none,some 137,some 139,none,some 141,some 48678,some 143,some 145,some 66254,
   some 147,some 149,some 88206,some 151,some 153,some 115206,some 155,some 157,some 159,none,
   some 890,some 161,some 163,some 1930,some 165,some 167,some 3706,some 169,some 171,some 6506,
   some 173,some 175,some 10666,some 177,some 179,some 16570,some 181,some 183,some 24650,some 185,
   some 187,some 35386,some 189,some 191,some 193,some 195,none,some 197,some 199,none,
   some 201,some 203,none,some 205,some 49308,some 207,some 209,some 66988,some 211,some 213,
   some 89052,some 215,some 217,some 116172,some 219,some 221,some 223,none,some 225,some 227,
   none,some 229,some 231,none,some 233,some 235,none,some 237,some 239,none,
   some 241,some 243,none,some 245,some 247,none,some 249,some 251,none,some 253,
   some 255,none]

private def hops : Array (Nat × Option (Nat × Nat)) :=
  #[(4,some (1,1)),(3,some (2,3)),(2,some (118,38)),(4,some (4,5)),(3,some (5,7)),(2,some (97,56)),
   (4,some (7,9)),(3,some (8,11)),(2,some (100,134)),(4,some (10,13)),(3,some (11,15)),(2,some (103,398)),
   (4,some (13,17)),(3,some (14,19)),(2,some (166,978)),(4,some (16,21)),(3,some (17,23)),(2,some (145,2058)),
   (4,some (19,25)),(3,some (20,27)),(2,some (148,3882)),(4,some (22,29)),(3,some (23,31)),(2,some (151,6738)),
   (4,some (25,33)),(3,some (26,35)),(2,some (190,10964)),(4,some (28,37)),(3,some (29,39)),(2,some (169,16940)),
   (4,some (31,41)),(3,some (32,43)),(2,some (172,25100)),(4,some (34,45)),(3,some (35,47)),(2,some (175,35924)),
   (4,some (37,49)),(3,some (38,51)),(2,some (178,49940)),(4,some (40,53)),(3,some (41,55)),(2,some (181,67724)),
   (4,some (43,57)),(3,some (44,59)),(2,some (184,89900)),(4,some (46,61)),(3,some (47,63)),(2,some (187,117140)),
   (5,some (0,4)),(6,some (48,65)),(7,some (49,67)),(5,some (3,10)),(6,some (51,69)),(7,some (52,71)),
   (5,some (6,74)),(6,some (54,73)),(7,some (55,75)),(5,some (9,290)),(6,some (57,77)),(7,some (58,79)),
   (5,some (12,802)),(6,some (60,81)),(7,some (61,83)),(5,some (15,1802)),(6,some (63,85)),(7,some (64,87)),
   (5,some (18,3530)),(6,some (66,89)),(7,some (67,91)),(5,some (21,6274)),(6,some (69,93)),(7,some (70,95)),
   (4,some (1,14)),(5,some (72,97)),(6,some (73,99)),(4,some (4,22)),(5,some (75,101)),(6,some (76,103)),
   (4,some (7,102)),(5,some (78,105)),(6,some (79,107)),(4,some (10,342)),(5,some (81,109)),(6,some (82,111)),
   (5,some (24,10372)),(6,some (84,113)),(7,some (85,115)),(5,some (27,16204)),(6,some (87,117)),(7,some (88,119)),
   (5,some (30,24204)),(6,some (90,121)),(7,some (91,123)),(5,some (33,34852)),(6,some (93,125)),(7,some (94,127)),
   (2,some (97,129)),(1,some (98,131)),(0,none),(2,some (100,133)),(1,some (101,135)),(0,none),
   (2,some (103,137)),(1,some (104,139)),(0,none),(6,some (106,141)),(5,some (36,48678)),(6,some (106,143)),
   (6,some (109,145)),(5,some (39,66254)),(6,some (109,147)),(6,some (112,149)),(5,some (114,88206)),(6,some (112,151)),
   (4,some (115,153)),(3,some (117,115206)),(4,some (115,155)),(2,some (118,157)),(1,some (119,159)),(0,none),
   (4,some (13,890)),(5,some (120,161)),(6,some (121,163)),(4,some (16,1930)),(5,some (123,165)),(6,some (124,167)),
   (4,some (19,3706)),(5,some (126,169)),(6,some (127,171)),(4,some (22,6506)),(5,some (129,173)),(6,some (130,175)),
   (4,some (25,10666)),(5,some (132,177)),(6,some (133,179)),(4,some (28,16570)),(5,some (135,181)),(6,some (136,183)),
   (4,some (31,24650)),(5,some (138,185)),(6,some (139,187)),(4,some (34,35386)),(5,some (141,189)),(6,some (142,191)),
   (2,some (145,193)),(1,some (146,195)),(0,none),(2,some (148,197)),(1,some (149,199)),(0,none),
   (2,some (151,201)),(1,some (152,203)),(0,none),(5,some (154,205)),(4,some (37,49308)),(5,some (154,207)),
   (5,some (157,209)),(4,some (40,66988)),(5,some (157,211)),(5,some (160,213)),(4,some (43,89052)),(5,some (160,215)),
   (4,some (163,217)),(3,some (165,116172)),(4,some (163,219)),(2,some (166,221)),(1,some (167,223)),(0,none),
   (2,some (169,225)),(1,some (170,227)),(0,none),(2,some (172,229)),(1,some (173,231)),(0,none),
   (2,some (175,233)),(1,some (176,235)),(0,none),(2,some (178,237)),(1,some (179,239)),(0,none),
   (2,some (181,241)),(1,some (182,243)),(0,none),(2,some (184,245)),(1,some (185,247)),(0,none),
   (2,some (187,249)),(1,some (188,251)),(0,none),(2,some (190,253)),(1,some (191,255)),(0,none)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 17000 in
private theorem checked : (List.range 192).all (checkTrace colorRows assigned hops) = true := by decide +kernel

set_option maxRecDepth 5500 in
private theorem count : frozen.1.1.length = 192 := by rfl

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_count : (ordinary colorRows assigned).length = 176 := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_rows : ((ordinary colorRows assigned).map Prod.fst).Nodup := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_colors : ((ordinary colorRows assigned).map (fun t => t.2.2)).Nodup := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem palette_count : (frozen.2.map Prod.snd).toFinset.card = 176 := by decide +kernel

theorem full_core : HallProbe.fullCore frozen = List.range frozen.1.1.length := by
  have data : marked frozen = HallProbe.Ranked.marks colorRows := marks_exact
  have paletteFits : (frozen.2.map Prod.snd).toFinset.card ≤ (ordinary colorRows assigned).length := by
    rw [palette_count,ordinary_count]
  have positive : (ordinary colorRows assigned).length < frozen.1.1.length := by
    rw [ordinary_count,count]
    decide
  have steps : (List.range frozen.1.1.length).all (checkTrace colorRows assigned hops) = true := by
    rw [count]
    exact checked
  exact HallProbe.Ranked.fullCore_from_trace frozen_shape colorRows assigned hops data
    ordinary_rows ordinary_colors paletteFits positive steps

theorem generated_eq : HallProbe.Induced.fromThreeSAT source = frozen := by
  rw [show HallProbe.Induced.fromThreeSAT source = HallProbe.Induced.trim expanded from rfl,
    expanded_eq,HallProbe.Induced.trim,full_core]
  exact HallProbe.Induced.project_all frozen_shape (fun i => List.mem_range.mpr i.isLt)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity

