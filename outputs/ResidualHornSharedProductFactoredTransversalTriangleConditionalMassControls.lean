import ResidualHornSharedProductFactoredTransversalTriangleConditionalMass

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)

set_option maxRecDepth 33000
set_option maxHeartbeats 13000000

private def noParent : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(1,true),(4,true)]]

theorem conditional_measure_resolves_three_overlapping_rows :
    OverlapPeel.choose [] noParent = none ∧
      conditionalCharge [] (noParent.headD []) (noParent.drop 1) = some 16 ∧
      OverlapPeel.totalWith charge ([],noParent) = some 112 ∧
      solveCNF noParent = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

private def odd : Equations := [⟨[0,1,2],true⟩]
private def units : CNF Nat := [[(0,true)],[(1,true)],[(2,true)]]

theorem pair_correction_supplies_missing_conditional_measure :
    OverlapPeel.total (odd,units) = none ∧
      pairSurvival (odd,units) = some 16 ∧ survival (odd,units) = some 16 :=
  ⟨rfl,rfl,rfl⟩

private def precisionRow : Row := [(0,true),(1,true),(2,true)]

private def precisionRest : CNF Nat :=
  [[(3,true)],[(3,false),(4,true)],[(3,false),(4,false),(5,true)],
   [(6,true)],[(6,false),(7,true)],[(6,false),(7,false),(8,true)]]

theorem a_marginal_can_require_one_unit_in_five_hundred_twelve :
    conditionalCharge [] precisionRow precisionRest = some 1 ∧
      ¬ ∃ w,conditionalCharge [] precisionRow precisionRest = some (8*w) := by
  have hit : conditionalCharge [] precisionRow precisionRest = some 1 := rfl
  refine ⟨hit,?_⟩
  rintro ⟨w,same⟩
  have eq := Option.some.inj (hit.symm.trans same)
  omega

private def four : CNF Nat := noParent ++ [[(0,true),(1,true),(5,true)]]

theorem four_overlapping_rows_can_stall_a_single_conditioning_level :
    OverlapPeel.chooseWith charge [] four = none ∧ four.Satisfiable :=
  ⟨rfl,fun _ => true,rfl⟩

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ConditionalMass
