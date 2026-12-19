import ResidualColourNeighbourhoodBoundaryNAECappedCutHardness
import ResidualColourNeighbourhoodBoundaryNAECappedCutErasure
import ResidualHornPairAllDepthFixtures

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 7500000

private def fanoPositive : Formula := NAE.fanoTriples.map (List.map (·,true))

private theorem fanoPositive_unsat : ¬ fanoPositive.NAESatisfiable := by
  rintro ⟨a,good⟩
  have colored := (NAE.positive_coloring fanoPositive (by decide) a).mp good
  have edges : NAE.edgesOf (fanoPositive.map (List.map Prod.fst)) = NAE.fanoEdges := by decide +kernel
  rw [edges] at colored
  exact NAE.fano_not_colored ⟨a,colored⟩

theorem empty_padding_control :
    (pad 5 8 []).length = 24 ∧ pairReduce (pad 5 8 []) = [] ∧
      (pad 5 8 []).NAESatisfiable ∧ AffineSubsumption.solveBoard ([],pad 5 8 []) = none := by
  refine ⟨rfl,by decide +kernel,(pad_sat 5 8 []).mpr ⟨fun _ => false,rfl⟩,?_⟩
  exact board_undecided [] (by decide) rfl (fun _ h => nomatch h)

theorem fano_padding_control :
    (pad 5 8 fanoPositive).length = 52 ∧
      pairReduce (pad 5 8 fanoPositive) = shifted 5 8 fanoPositive ∧
      ¬ (pad 5 8 fanoPositive).NAESatisfiable ∧
      AffineSubsumption.solveBoard ([],pad 5 8 fanoPositive) = none := by
  refine ⟨rfl,by decide +kernel,fun sat => fanoPositive_unsat ((pad_sat 5 8 _).mp sat),?_⟩
  refine board_undecided fanoPositive (by decide) (by decide) ?_
  change ∀ r ∈ fanoPositive, r.length = 3 ∧ (r.map Prod.fst).Nodup
  decide +kernel

#eval ((pad 5 8 []).length,(pairReduce (pad 5 8 [])).length,
  (pad 5 8 fanoPositive).length,(pairReduce (pad 5 8 fanoPositive)).length)

#print axioms empty_padding_control
#print axioms fano_padding_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.CappedCut
