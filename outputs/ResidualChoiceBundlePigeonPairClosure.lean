import ResidualChoiceBundlePairCertificate
import ResidualChoiceBundlePairClosureNative
import ResidualChoiceBundlePigeonHall

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Pigeon

open ConflictTransversal ConflictTransversal.ClassRelaxation

private def c (n : Nat) : Color := Sum.inl n

private def markTable : List Mark :=
  [(0,((0,0),c 1)),(0,((0,1),c 2)),(0,((0,2),c 3)),(1,((1,0),c 4)),
   (1,((1,1),c 5)),(1,((1,2),c 6)),(2,((2,0),c 7)),(2,((2,1),c 8)),
   (2,((2,2),c 9)),(3,((3,0),c 10)),(3,((3,1),c 11)),(3,((3,2),c 12)),
   (4,((4,0),c 1)),(4,((4,1),c 25)),(5,((5,0),c 25)),(5,((5,1),c 4)),
   (6,((6,0),c 2)),(6,((6,1),c 26)),(7,((7,0),c 26)),(7,((7,1),c 5)),
   (8,((8,0),c 3)),(8,((8,1),c 27)),(9,((9,0),c 27)),(9,((9,1),c 6)),
   (10,((10,0),c 7)),(10,((10,1),c 28)),(11,((11,0),c 28)),(11,((11,1),c 13)),
   (12,((12,0),c 8)),(12,((12,1),c 29)),(13,((13,0),c 29)),(13,((13,1),c 14)),
   (14,((14,0),c 9)),(14,((14,1),c 30)),(15,((15,0),c 30)),(15,((15,1),c 15)),
   (16,((16,0),c 10)),(16,((16,1),c 31)),(17,((17,0),c 31)),(17,((17,1),c 13)),
   (18,((18,0),c 11)),(18,((18,1),c 32)),(19,((19,0),c 32)),(19,((19,1),c 14)),
   (20,((20,0),c 12)),(20,((20,1),c 33)),(21,((21,0),c 33)),(21,((21,1),c 15)),
   (22,((22,0),c 16)),(22,((22,1),c 34)),(23,((23,0),c 34)),(23,((23,1),c 19)),
   (24,((24,0),c 17)),(24,((24,1),c 35)),(25,((25,0),c 35)),(25,((25,1),c 20)),
   (26,((26,0),c 18)),(26,((26,1),c 36)),(27,((27,0),c 36)),(27,((27,1),c 21)),
   (28,((28,0),c 16)),(28,((28,1),c 37)),(29,((29,0),c 37)),(29,((29,1),c 22)),
   (30,((30,0),c 17)),(30,((30,1),c 38)),(31,((31,0),c 38)),(31,((31,1),c 23)),
   (32,((32,0),c 18)),(32,((32,1),c 39)),(33,((33,0),c 39)),(33,((33,1),c 24)),
   (34,((34,0),c 19)),(34,((34,1),c 40)),(35,((35,0),c 40)),(35,((35,1),c 22)),
   (36,((36,0),c 20)),(36,((36,1),c 41)),(37,((37,0),c 41)),(37,((37,1),c 23)),
   (38,((38,0),c 21)),(38,((38,1),c 42)),(39,((39,0),c 42)),(39,((39,1),c 24)),
   (40,((40,0),c 1)),(40,((40,1),c 13)),(41,((41,0),c 2)),(41,((41,1),c 14)),
   (42,((42,0),c 3)),(42,((42,1),c 15)),(43,((43,0),c 4)),(43,((43,1),c 16)),
   (44,((44,0),c 5)),(44,((44,1),c 17)),(45,((45,0),c 6)),(45,((45,1),c 18)),
   (46,((46,0),c 7)),(46,((46,1),c 19)),(47,((47,0),c 8)),(47,((47,1),c 20)),
   (48,((48,0),c 9)),(48,((48,1),c 21)),(49,((49,0),c 10)),(49,((49,1),c 22)),
   (50,((50,0),c 11)),(50,((50,1),c 23)),(51,((51,0),c 12)),(51,((51,1),c 24))]

private def pairTable : Plan :=
  [((4,((4,0),c 1)),(40,((40,0),c 1))),((5,((5,1),c 4)),(43,((43,0),c 4))),
   ((6,((6,0),c 2)),(41,((41,0),c 2))),((7,((7,1),c 5)),(44,((44,0),c 5))),
   ((8,((8,0),c 3)),(42,((42,0),c 3))),((9,((9,1),c 6)),(45,((45,0),c 6))),
   ((10,((10,0),c 7)),(46,((46,0),c 7))),((11,((11,1),c 13)),(17,((17,1),c 13))),
   ((12,((12,0),c 8)),(47,((47,0),c 8))),((13,((13,1),c 14)),(19,((19,1),c 14))),
   ((14,((14,0),c 9)),(48,((48,0),c 9))),((15,((15,1),c 15)),(21,((21,1),c 15))),
   ((16,((16,0),c 10)),(49,((49,0),c 10))),((18,((18,0),c 11)),(50,((50,0),c 11))),
   ((20,((20,0),c 12)),(51,((51,0),c 12))),((22,((22,0),c 16)),(28,((28,0),c 16))),
   ((23,((23,1),c 19)),(34,((34,0),c 19))),((24,((24,0),c 17)),(30,((30,0),c 17))),
   ((25,((25,1),c 20)),(36,((36,0),c 20))),((26,((26,0),c 18)),(32,((32,0),c 18))),
   ((27,((27,1),c 21)),(38,((38,0),c 21))),((29,((29,1),c 22)),(35,((35,1),c 22))),
   ((31,((31,1),c 23)),(37,((37,1),c 23))),((33,((33,1),c 24)),(39,((39,1),c 24)))]

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 22000 in
private theorem marks : marked input = markTable := by decide +kernel

set_option maxHeartbeats 15000000 in
set_option maxRecDepth 22000 in
private theorem pairs : pool input = pairTable := by
  unfold pool
  rw [marks]
  decide +kernel

private def raw : Family :=
  [((4,some 40),[[c 1],[c 1,c 13],[c 25,c 1],[c 25,c 13]]),
   ((5,some 43),[[c 4],[c 25,c 4],[c 25,c 16],[c 4,c 16]]),
   ((6,some 41),[[c 2],[c 2,c 14],[c 26,c 2],[c 26,c 14]]),
   ((7,some 44),[[c 5],[c 26,c 5],[c 26,c 17],[c 5,c 17]]),
   ((8,some 42),[[c 3],[c 3,c 15],[c 27,c 3],[c 27,c 15]]),
   ((9,some 45),[[c 6],[c 27,c 6],[c 27,c 18],[c 6,c 18]]),
   ((10,some 46),[[c 7],[c 7,c 19],[c 28,c 7],[c 28,c 19]]),
   ((11,some 17),[[c 13],[c 28,c 31],[c 28,c 13],[c 31,c 13]]),
   ((12,some 47),[[c 8],[c 8,c 20],[c 29,c 8],[c 29,c 20]]),
   ((13,some 19),[[c 14],[c 29,c 32],[c 29,c 14],[c 32,c 14]]),
   ((14,some 48),[[c 9],[c 9,c 21],[c 30,c 9],[c 30,c 21]]),
   ((15,some 21),[[c 15],[c 30,c 33],[c 30,c 15],[c 33,c 15]]),
   ((16,some 49),[[c 10],[c 10,c 22],[c 31,c 10],[c 31,c 22]]),
   ((18,some 50),[[c 11],[c 11,c 23],[c 32,c 11],[c 32,c 23]]),
   ((20,some 51),[[c 12],[c 12,c 24],[c 33,c 12],[c 33,c 24]]),
   ((22,some 28),[[c 16],[c 37,c 16],[c 34,c 16],[c 34,c 37]]),
   ((23,some 34),[[c 19],[c 34,c 19],[c 34,c 40],[c 40,c 19]]),
   ((24,some 30),[[c 17],[c 38,c 17],[c 35,c 17],[c 35,c 38]]),
   ((25,some 36),[[c 20],[c 35,c 20],[c 35,c 41],[c 41,c 20]]),
   ((26,some 32),[[c 18],[c 39,c 18],[c 36,c 18],[c 36,c 39]]),
   ((27,some 38),[[c 21],[c 36,c 21],[c 36,c 42],[c 42,c 21]]),
   ((29,some 35),[[c 22],[c 37,c 40],[c 37,c 22],[c 40,c 22]]),
   ((31,some 37),[[c 23],[c 38,c 41],[c 38,c 23],[c 41,c 23]]),
   ((33,some 39),[[c 24],[c 39,c 42],[c 39,c 24],[c 42,c 24]]),
   ((0,none),[[c 1],[c 2],[c 3]]),
   ((1,none),[[c 4],[c 5],[c 6]]),
   ((2,none),[[c 7],[c 8],[c 9]]),
   ((3,none),[[c 10],[c 11],[c 12]])]

private def normalized : Family :=
  [((4,some 40),[[c 1],[c 25,c 13]]),
   ((5,some 43),[[c 4],[c 25,c 16]]),
   ((6,some 41),[[c 2],[c 26,c 14]]),
   ((7,some 44),[[c 5],[c 26,c 17]]),
   ((8,some 42),[[c 3],[c 27,c 15]]),
   ((9,some 45),[[c 6],[c 27,c 18]]),
   ((10,some 46),[[c 7],[c 28,c 19]]),
   ((11,some 17),[[c 13],[c 28,c 31]]),
   ((12,some 47),[[c 8],[c 29,c 20]]),
   ((13,some 19),[[c 14],[c 29,c 32]]),
   ((14,some 48),[[c 9],[c 30,c 21]]),
   ((15,some 21),[[c 15],[c 30,c 33]]),
   ((16,some 49),[[c 10],[c 31,c 22]]),
   ((18,some 50),[[c 11],[c 32,c 23]]),
   ((20,some 51),[[c 12],[c 33,c 24]]),
   ((22,some 28),[[c 16],[c 34,c 37]]),
   ((23,some 34),[[c 19],[c 34,c 40]]),
   ((24,some 30),[[c 17],[c 35,c 38]]),
   ((25,some 36),[[c 20],[c 35,c 41]]),
   ((26,some 32),[[c 18],[c 36,c 39]]),
   ((27,some 38),[[c 21],[c 36,c 42]]),
   ((29,some 35),[[c 22],[c 37,c 40]]),
   ((31,some 37),[[c 23],[c 38,c 41]]),
   ((33,some 39),[[c 24],[c 39,c 42]]),
   ((0,none),[[c 1],[c 2],[c 3]]),
   ((1,none),[[c 4],[c 5],[c 6]]),
   ((2,none),[[c 7],[c 8],[c 9]]),
   ((3,none),[[c 10],[c 11],[c 12]])]

private theorem groups_exact : groups input = raw.map Prod.fst := by
  unfold groups paired
  rw [pairs]
  decide +kernel

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 20000 in
private theorem raw_exact : family input = raw := by
  unfold family bundles
  rw [groups_exact,marks,pairs]
  decide +kernel

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 30000 in
private theorem normalized_exact : Support.normalize (family input) = normalized := by
  rw [raw_exact,Support.normalize]
  apply Interface.normalizeBy_eq_fixed (n := 1)
  · decide +kernel
  · decide +kernel
  · decide +kernel

private def block : Family :=
  [27,26,25,24,23,20,19,14,11,10,5,4,22,18,17,13,9,8,3,2,21,16,15,12,7,6,1,0].map (fun i => normalized.getD i ((0,none),[]))

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 18000 in
private theorem block_exact : Support.split (family input) = [block] := by
  rw [Support.split,normalized_exact]
  apply beq_iff_eq.mp
  decide +kernel

private def rows : Certificate.Mask :=
  #[0x5596ffffffffdb0,0xffff5596ffffb68,0xffffffff55966d8,0x5959ffffffffd86,
   0xffff5959ffffb45,0xffffffff59596c3,0x6765ffffffffc36,0xffff6765ffffa2d,
   0xffffffff676561b,0x967fffffffff1b6,0xffff967fffff16d,0xffffffff967f0db,
   0xffffffffff7cffb,0xffffffffd7d4edf,0xfffffffff7f3fdf,0xffffffffdf51efb,
   0xffffffffdfcfeff,0xfffffffff745fdb,0xffffffffff3fffb,0xffffffff55166df,
   0xffffffff7cff7ff,0xfffffffff47ffdb,0xfffffffff3fffdf,0xffffffff51596fb,
   0xffffffffcfffeff,0xffffffff47657db,0xffffffff3fff7ff,0xffffffff167fedb,
   0xffffff7cffffffd,0xffffd7d4fffff6f,0xfffff7f3fffffef,0xffffdf51fffff7d,
   0xffffdfcffffff7f,0xfffff745fffffed,0xffffff3fffffffd,0xffff5516ffffb6f,
   0xffff7cffffffbff,0xfffff47ffffffed,0xfffff3fffffffef,0xffff5159ffffb7d,
   0xffffcffffffff7f,0xffff4765ffffbed,0xffff3fffffffbff,0xffff167ffffff6d,
   0xff7cffffffffffe,0xd7d4fffffffffb7,0xf7f3ffffffffff7,0xdf51fffffffffbe,
   0xdfcffffffffffbf,0xf745ffffffffff6,0xff3fffffffffffe,0x5516ffffffffdb7,
   0x7cffffffffffdff,0xf47fffffffffff6,0xf3ffffffffffff7,0x5159ffffffffdbe,
   0xcffffffffffffbf,0x4765ffffffffdf6,0x3fffffffffffdff,0x167ffffffffffb6]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 40000 in
private theorem certificate_verified : Certificate.check block rows = true := by
  decide +kernel

theorem preparation_exact : prepare (family input) = [close block] := by
  rw [prepare,block_exact]
  rfl

theorem all_prepared_boards_pass : (prepare (family input)).all passes = true := by
  simpa only [preparation_exact,List.all_cons,List.all_nil,Bool.and_true] using
    Certificate.check_sound certificate_verified

theorem prepared_board_unsatisfiable :
    ∃ board ∈ prepare (family input), passes board = true ∧ ¬ Satisfies board.1 board.2 := by
  have unique : ((family input).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup input
  have grouped := wellGrouped_aligned shape (labeled_aligned formula) separated
  have rejected : ¬ Packable (family input) := fun yes => no_transversal ((family_exact shape grouped).mp yes)
  refine ⟨close block,by rw [preparation_exact]; simp,Certificate.check_sound certificate_verified,?_⟩
  intro sat
  apply rejected
  apply (prepare_exact unique).mpr
  intro board listed
  rw [preparation_exact] at listed
  exact (List.mem_singleton.mp listed).symm ▸ sat

theorem full_Hall_core_escapes_pair_closure :
    Shape input ∧ SeparateRows.Separated input ∧ HallProbe.Induced.CoreOnly input ∧
      (prepare (family input)).length = 1 ∧ (prepare (family input)).all passes = true ∧
      ¬ HasTransversal input.1 :=
  ⟨shape,separated,full_core,by rw [preparation_exact]; rfl,all_prepared_boards_pass,no_transversal⟩

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.Pigeon
