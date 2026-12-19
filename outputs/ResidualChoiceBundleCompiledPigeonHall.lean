import ResidualChoiceBundleCompiledPigeonMarks
import ResidualChoiceHallRankedTables

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon

open ConflictTransversal ConflictTransversal.ClassRelaxation
open HallProbe.Ranked (ordinary checkTrace)

private def assigned : Array (Option Nat) :=
  #[some 1,some 3,some 38,some 5,some 7,some 94,some 9,some 11,
   some 196,some 13,some 15,some 416,some 17,some 890,some 19,some 21,
   some 1932,some 23,some 25,some 3710,some 27,some 29,some 6512,some 31,
   some 33,some 10674,some 35,some 37,some 16580,some 39,some 41,some 24662,
   some 43,some 45,some 35400,some 47,some 49,some 49322,some 51,some 53,
   some 66992,some 55,some 57,some 89058,some 59,some 61,some 116180,some 63,
   some 65,some 149078,some 67,some 69,some 188520,some 71,some 73,some 235322,
   some 75,some 77,some 290342,some 79,some 81,some 354504,some 83,some 85,
   some 428762,some 87,some 4,some 89,some 91,some 802,some 93,some 95,
   some 6274,some 97,some 99,some 24202,some 101,some 103,some 14,some 105,
   some 107,some 1804,some 109,some 111,some 10372,some 113,some 115,some 34852,
   some 117,some 119,some 121,some 3534,some 123,some 125,some 16206,some 127,
   some 129,some 48678,some 131,some 133,some 135,none,some 44,some 137,
   some 139,some 141,some 66256,some 143,some 145,some 147976,some 147,some 149,
   some 151,none,some 66,some 153,some 155,some 157,some 88210,some 159,
   some 161,some 187282,some 163,some 165,some 167,none,some 169,some 171,
   none,some 173,some 115212,some 175,some 177,some 233940,some 179,some 181,
   some 183,none,some 124,some 185,some 187,some 189,some 191,none,
   some 193,some 288814,some 195,some 197,some 199,none,some 158,some 201,
   some 203,some 205,some 207,none,some 209,some 352816,some 211,some 213,
   some 215,none,some 217,some 219,none,some 221,some 223,none,
   some 225,some 426906,some 227,some 229,some 231,none,some 308,some 233,
   some 235,some 237,some 239,none,some 241,some 243,none,some 245,
   some 247,none,some 360,some 249,some 251,some 253,some 255,none,
   some 257,some 259,none,some 261,some 263,none,some 265,some 267,
   none,some 269,some 271,none,some 273,some 275,none,some 277,
   some 279,none]

private def hops : Array (Nat × Option (Nat × Nat)) :=
  #[(4,some (1,1)),(3,some (2,3)),(2,some (100,38)),(4,some (4,5)),(3,some (5,7)),(2,some (136,94)),
   (4,some (7,9)),(3,some (8,11)),(2,some (172,196)),(4,some (10,13)),(3,some (11,15)),(2,some (208,416)),
   (5,some (13,17)),(4,some (103,890)),(5,some (13,19)),(5,some (16,21)),(4,some (115,1932)),(5,some (16,23)),
   (3,some (19,25)),(2,some (127,3710)),(3,some (19,27)),(4,some (22,29)),(3,some (141,6512)),(4,some (22,31)),
   (4,some (25,33)),(3,some (153,10674)),(4,some (25,35)),(3,some (28,37)),(2,some (163,16580)),(3,some (28,39)),
   (4,some (31,41)),(3,some (177,24662)),(4,some (31,43)),(4,some (34,45)),(3,some (189,35400)),(4,some (34,47)),
   (3,some (37,49)),(2,some (199,49322)),(3,some (37,51)),(3,some (40,53)),(2,some (142,66992)),(3,some (40,55)),
   (3,some (43,57)),(2,some (154,89058)),(3,some (43,59)),(3,some (46,61)),(2,some (166,116180)),(3,some (46,63)),
   (3,some (49,65)),(2,some (178,149078)),(3,some (49,67)),(3,some (52,69)),(2,some (190,188520)),(3,some (52,71)),
   (3,some (55,73)),(2,some (202,235322)),(3,some (55,75)),(3,some (58,77)),(2,some (181,290342)),(3,some (58,79)),
   (3,some (61,81)),(2,some (193,354504)),(3,some (61,83)),(3,some (64,85)),(2,some (205,428762)),(3,some (64,87)),
   (5,some (0,4)),(6,some (66,89)),(7,some (67,91)),(6,some (12,802)),(7,some (69,93)),(8,some (70,95)),
   (5,some (21,6274)),(6,some (72,97)),(7,some (73,99)),(5,some (30,24202)),(6,some (75,101)),(7,some (76,103)),
   (4,some (1,14)),(5,some (78,105)),(6,some (79,107)),(6,some (79,1804)),(7,some (81,109)),(8,some (82,111)),
   (5,some (24,10372)),(6,some (84,113)),(7,some (85,115)),(5,some (33,34852)),(6,some (87,117)),(7,some (88,119)),
   (5,some (91,121)),(4,some (18,3534)),(5,some (91,123)),(5,some (94,125)),(4,some (27,16206)),(5,some (94,127)),
   (4,some (97,129)),(3,some (99,48678)),(4,some (97,131)),(2,some (100,133)),(1,some (101,135)),(0,none),
   (2,some (112,44)),(3,some (102,137)),(4,some (103,139)),(5,some (106,141)),(4,some (39,66256)),(5,some (106,143)),
   (4,some (109,145)),(3,some (111,147976)),(4,some (109,147)),(2,some (112,149)),(1,some (113,151)),(0,none),
   (2,some (124,66)),(3,some (114,153)),(4,some (115,155)),(5,some (118,157)),(4,some (42,88210)),(5,some (118,159)),
   (4,some (121,161)),(3,some (123,187282)),(4,some (121,163)),(2,some (124,165)),(1,some (125,167)),(0,none),
   (2,some (127,169)),(1,some (128,171)),(0,none),(5,some (130,173)),(4,some (45,115212)),(5,some (130,175)),
   (4,some (133,177)),(3,some (135,233940)),(4,some (133,179)),(2,some (136,181)),(1,some (137,183)),(0,none),
   (2,some (148,124)),(3,some (138,185)),(4,some (139,187)),(2,some (142,189)),(1,some (143,191)),(0,none),
   (4,some (145,193)),(3,some (147,288814)),(4,some (145,195)),(2,some (148,197)),(1,some (149,199)),(0,none),
   (2,some (160,158)),(3,some (150,201)),(4,some (151,203)),(2,some (154,205)),(1,some (155,207)),(0,none),
   (4,some (157,209)),(3,some (159,352816)),(4,some (157,211)),(2,some (160,213)),(1,some (161,215)),(0,none),
   (2,some (163,217)),(1,some (164,219)),(0,none),(2,some (166,221)),(1,some (167,223)),(0,none),
   (4,some (169,225)),(3,some (171,426906)),(4,some (169,227)),(2,some (172,229)),(1,some (173,231)),(0,none),
   (2,some (184,308)),(3,some (174,233)),(4,some (175,235)),(2,some (178,237)),(1,some (179,239)),(0,none),
   (2,some (181,241)),(1,some (182,243)),(0,none),(2,some (184,245)),(1,some (185,247)),(0,none),
   (2,some (196,360)),(3,some (186,249)),(4,some (187,251)),(2,some (190,253)),(1,some (191,255)),(0,none),
   (2,some (193,257)),(1,some (194,259)),(0,none),(2,some (196,261)),(1,some (197,263)),(0,none),
   (2,some (199,265)),(1,some (200,267)),(0,none),(2,some (202,269)),(1,some (203,271)),(0,none),
   (2,some (205,273)),(1,some (206,275)),(0,none),(2,some (208,277)),(1,some (209,279)),(0,none)]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 17000 in
private theorem checked : (List.range 210).all (checkTrace colorRows assigned hops) = true := by decide +kernel

set_option maxRecDepth 5500 in
private theorem count : frozen.1.1.length = 210 := by rfl

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_count : (ordinary colorRows assigned).length = 188 := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_rows : ((ordinary colorRows assigned).map Prod.fst).Nodup := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem ordinary_colors : ((ordinary colorRows assigned).map (fun t => t.2.2)).Nodup := by decide +kernel

set_option maxHeartbeats 13000000 in
set_option maxRecDepth 16000 in
private theorem palette_count : (frozen.2.map Prod.snd).toFinset.card = 188 := by decide +kernel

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

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledPigeon
