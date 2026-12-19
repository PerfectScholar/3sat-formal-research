import ResidualAffineObservationRankAbsorptionCertificate
import ResidualAffineObservationRankAbsorptionNative
import ResidualAffineObservationRankAbsorptionTriangle

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineRows (Eqn)
open AffineClauseVolume (Query Satisfiable)
open AffineObservationRank.Conditioned (observationRank)
open AffineObservationRank.Conditioned.Shared.Absorbed (Job certifies certifies_empty triangleBoard triangleDenial triangle_promotes)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 14500000
set_option maxRecDepth 26000

private def makeQuery (rs : List (List Nat)) : Query :=
  (rs.map fun ns => ⟨ns,true⟩,rs.map fun ns => ns.map fun v => (v,false))

private def table : List (List Nat) :=
 [  [0,1,2],
  [3,1,5],
  [6,3,8],
  [8,10,11],
  [8,11,14],
  [10,11,14],
  [2,5,20],
  [21,2,23],
  [24,21,26],
  [26,28,29],
  [26,29,32],
  [28,29,32],
  [6,37,38],
  [6,38,41],
  [37,38,41],
  [24,46,47],
  [24,47,50],
  [46,47,50],
  [54,55,56],
  [0,54,59],
  [59,61,62],
  [59,62,65],
  [61,62,65],
  [69,55,71],
  [0,69,74],
  [74,76,77],
  [74,77,80],
  [76,77,80],
  [56,71,86],
  [87,56,89],
  [90,87,92],
  [92,94,95],
  [92,95,98],
  [94,95,98],
  [90,103,104],
  [90,104,107],
  [103,104,107]]

private def posUnit : CNF Nat := [[(0,true)]]

private def actual : Query := SharedStack.query posUnit

private def pinOff (v : Nat) : Eqn := ⟨[v],false⟩

private def hint (i : Nat) (base learned : List Nat) (out : Option Nat) : Job :=
  ⟨(base.map fun j => ⟨table[j]?.getD [],true⟩) ++ learned.map pinOff,
    (table[i]?.getD []).map (fun v => (v,false)),out.elim ⟨[],false⟩ pinOff⟩

private def trace : List Job :=
 [  hint 3 [3,4,5] [] (some 8),
  hint 4 [] [8] none,
  hint 5 [3] [8] none,
  hint 9 [9,10,11] [] (some 26),
  hint 10 [] [26] none,
  hint 11 [9] [26] none,
  hint 12 [12,13,14] [] (some 6),
  hint 13 [] [6] none,
  hint 14 [12] [6] none,
  hint 15 [15,16,17] [] (some 24),
  hint 16 [] [24] none,
  hint 17 [15] [24] none,
  hint 20 [20,21,22] [] (some 59),
  hint 21 [] [59] none,
  hint 22 [20] [59] none,
  hint 25 [25,26,27] [] (some 74),
  hint 26 [] [74] none,
  hint 27 [25] [74] none,
  hint 28 [18,19,23,24,28] [74,59] (some 56),
  hint 29 [] [56] none,
  hint 31 [31,32,33] [] (some 92),
  hint 32 [] [92] none,
  hint 33 [31] [92] none,
  hint 34 [34,35,36] [] (some 90),
  hint 35 [] [90] none,
  hint 36 [34] [90] none,
  hint 1 [1,2] [6,8] (some 1),
  hint 2 [] [6] none,
  hint 6 [1,2] [1,6,8] none,
  hint 7 [7,8] [24,26] (some 2),
  hint 8 [] [24] none,
  hint 18 [] [56] none,
  hint 19 [] [59] none,
  hint 23 [0,24] [2,1,74] none,
  hint 24 [] [74] none,
  hint 30 [] [90] none,
  hint 0 [] [2] none]

theorem raw_unit_geometry : actual = makeQuery table := by
  have equal : (actual == makeQuery table) = true := by decide +kernel
  exact beq_iff_eq.mp equal

theorem raw_unit_triangle_pin {a : Nat → Bool} (model : (RankOneClosure.close actual).1.Holds a) :
    a 8 = false := by
  have parity : triangleBoard 8 10 11 14 ⊆ actual.1 := by
    rw [raw_unit_geometry]
    intro e used
    rcases List.mem_cons.mp used with rfl | rest
    · apply List.contains_iff_mem.mp
      decide +kernel
    · rcases List.mem_cons.mp rest with rfl | last
      · apply List.contains_iff_mem.mp
        decide +kernel
      · obtain rfl := List.mem_singleton.mp last
        apply List.contains_iff_mem.mp
        decide +kernel
  have deny : triangleDenial 8 10 11 ∈ actual.2 := by
    rw [raw_unit_geometry]
    apply List.contains_iff_mem.mp
    decide +kernel
  exact triangle_promotes parity deny model

theorem raw_unit_certificate : trace.length = 37 ∧ certifies (makeQuery table) trace = true := by
  decide +kernel

theorem raw_unit_closes : (RankOneClosure.close actual).2 = [] := by
  rw [raw_unit_geometry]
  exact certifies_empty raw_unit_certificate.2

private theorem raw_unit_positive : posUnit ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,rfl⟩⟩
  intro c hc
  obtain rfl := List.mem_singleton.mp hc
  decide +kernel

theorem raw_unit_recovered : solve 0 0 posUnit = some true :=
  solve_of_cleared raw_unit_positive raw_unit_closes

private def triangle : Query := makeQuery [[0,1,2],[0,2,3],[1,2,3]]

private def openTriangle : Query := (triangle.1.take 2,triangle.2)

theorem triangle_contraction :
    observationRank triangle = 1 ∧ (RankOneClosure.close triangle).2 = [] ∧
      observationRank (RankOneClosure.close triangle) = 0 := by
  decide +kernel

theorem one_parity_removed :
    observationRank openTriangle = 2 ∧ (RankOneClosure.close openTriangle).2.length = 3 ∧
      observationRank (RankOneClosure.close openTriangle) = 2 := by
  decide +kernel

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.Absorbed.Replay