import ResidualHornSharedProductFactoredTransversalTriangleProjectedMassNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query)

set_option maxRecDepth 38000
set_option maxHeartbeats 22000000

private def threeUnits : CNF Nat := [[(0,true)],[(1,true)],[(2,true)]]
private def hiddenParity : Equations := [⟨[0,1,2,3],true⟩]

theorem projection_resolves_the_hidden_parity_stall :
    survival (hiddenParity,threeUnits) = none ∧
    ((projectedSurvival (hiddenParity,threeUnits)).map fun r => decide (0 < r.2 ∧ 8*r.1 = r.2)) =
      some true := ⟨rfl,rfl⟩

private def linkedUnits : CNF Nat := [[(0,true)],[(1,true)]]
private def hiddenLink : Equations := [⟨[0,2],false⟩,⟨[1,2],true⟩]

theorem projection_keeps_the_constraint_between_visible_variables :
    ((projectedSurvival (hiddenLink,linkedUnits)).map fun r => decide (0 < r.2 ∧ r.1 = 0)) =
      some true ∧
    ((projectedSurvival ([],linkedUnits)).map fun r => decide (0 < r.2 ∧ 4*r.1 = r.2)) =
      some true :=
  ⟨rfl,rfl⟩

private def pivot : Clause Nat := [(5,true),(6,true),(7,true)]
private def guarded : Clause Nat := [(5,false),(3,true),(14,true)]
private def leaves : CNF Nat :=
  [[(0,true),(8,true),(9,true)],[(1,true),(10,true),(11,true)],[(2,true),(12,true),(13,true)]]
private def ordinary : CNF Nat := pivot :: guarded :: leaves
private def source : CNF Nat :=
  AffineCertificate.rows (0,1,4,false) ++ AffineCertificate.rows (2,3,4,true) ++ ordinary

private def sliced : Query :=
  (ConditionalMass.condition (sourceBoard source).1 pivot,guarded :: leaves)

theorem raw_3sat_exposes_an_independent_slice_after_the_pivot :
    (source.all fun c => decide (c.length = 3)) = true ∧
    (sourceBoard source).2 = ordinary ∧
    survival sliced = none ∧
    ((projectedSurvival sliced).map fun r => decide (0 < r.2 ∧ 512*r.1 = 343*r.2)) = some true ∧
    solve (sourceBoard source) = none ∧
    solveProjected (sourceBoard source) = some true ∧
    solveProjectedCNF source = some true := by decide +kernel

#eval solveCNF source

private def visibleParity : Equations := [⟨[0,1,2,3,4],true⟩]
private def fiveUnits : CNF Nat := [[(0,true)],[(1,true)],[(2,true)],[(3,true)],[(4,true)]]

theorem a_fully_visible_parity_can_still_leave_the_solver_undecided :
    solveProjected (visibleParity,fiveUnits) = none ∧ AffineClauseVolume.Satisfiable (visibleParity,fiveUnits) := by
  refine ⟨rfl,fun _ => true,?_,rfl⟩
  intro row used
  have eq : row = ⟨[0,1,2,3,4],true⟩ := by simpa [visibleParity] using used
  subst row
  rfl

#print axioms projectionEquiv
#print axioms projection_card
#print axioms projected_survival_exact
#print axioms projected_survival_poly
#print axioms source_board_sat
#print axioms solve_projected_cnf_exact
#print axioms solve_projected_cnf_poly
#print axioms projection_resolves_the_hidden_parity_stall
#print axioms projection_keeps_the_constraint_between_visible_variables
#print axioms raw_3sat_exposes_an_independent_slice_after_the_pivot
#print axioms a_fully_visible_parity_can_still_leave_the_solver_undecided

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
