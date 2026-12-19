import ResidualHornSharedProductFactoredTransversalTriangleDualParityNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open AffineClauseVolume (Query)

set_option maxRecDepth 40000
set_option maxHeartbeats 25000000

private def leaves : CNF Nat := (List.range 5).map fun x => [(x,true),(x+5,true)]
private def coupled (a b : Bool) : Query := ([⟨[0,1,2,3,4],a⟩,⟨[5,6,7,8,9],b⟩],leaves)

theorem two_shared_equations_resolve_the_prior_single_cut_stall :
    paritySurvival (coupled true true) = none ∧
    ((dualParitySurvival (coupled true true)).map fun r => decide (0 < r.2 ∧ 256*r.1 = 61*r.2)) = some true ∧
    ((dualParitySurvival (coupled false false)).map fun r => decide (0 < r.2 ∧ 64*r.1 = 15*r.2)) = some true ∧
    solveDualParity (coupled true true) = some true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def duplicate (b : Bool) : Query := ([⟨[0,1],true⟩,⟨[0,1],b⟩],[[(0,true)]])

theorem a_dependent_pair_uses_the_relative_rank_and_detects_incompatibility :
    ((dualParitySurvival (duplicate true)).map fun r => decide (0 < r.2 ∧ 2*r.1 = r.2)) = some true ∧
    dualParitySurvival (duplicate false) = some (0,1) := by
  exact ⟨rfl,rfl⟩

private def raw : CNF Nat :=
  AffineCertificate.rows (0,1,10,false) ++ AffineCertificate.rows (10,2,11,false) ++
    AffineCertificate.rows (11,3,4,true) ++
    AffineCertificate.rows (5,6,12,false) ++ AffineCertificate.rows (12,7,13,false) ++
    AffineCertificate.rows (13,8,9,true) ++
    (List.range 5).map (fun x => [(x,true),(x+5,true),(x+5,true)])

theorem raw_3sat_can_expose_two_links_after_projection :
    (raw.all fun c => decide (c.length = 3)) = true ∧
    (paritySource raw).1.length = 2 ∧
    paritySurvival (paritySource raw) = none ∧
    solveDualParity (paritySource raw) = some true ∧
    solveDualParityCNF raw = some true := by decide +kernel

#print axioms two_slice_fraction_exact
#print axioms dual_phase_profile_exact
#print axioms joint_character_count
#print axioms dual_parity_blend_exact
#print axioms dual_parity_survival_exact
#print axioms dual_parity_survival_poly
#print axioms solve_dual_parity_cnf_exact
#print axioms solve_dual_parity_cnf_poly
#print axioms two_shared_equations_resolve_the_prior_single_cut_stall
#print axioms a_dependent_pair_uses_the_relative_rank_and_detects_incompatibility
#print axioms raw_3sat_can_expose_two_links_after_projection

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
