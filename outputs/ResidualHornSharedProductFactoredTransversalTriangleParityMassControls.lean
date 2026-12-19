import ResidualHornSharedProductFactoredTransversalTriangleParityMassNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open AffineClauseVolume (Query)

set_option maxRecDepth 39000
set_option maxHeartbeats 21000000

private def leaves : CNF Nat := (List.range 5).map fun x => [(x,true),(x+5,true)]
private def coupled (b : Bool) : Query := ([⟨[0,1,2,3,4],b⟩],leaves)

theorem one_shared_parity_resolves_the_five_binary_clauses :
    solveRanked (coupled true) = none ∧
    ((paritySurvival (coupled true)).map fun r => decide (0 < r.2 ∧ 256*r.1 = 61*r.2)) = some true ∧
    ((paritySurvival (coupled false)).map fun r => decide (0 < r.2 ∧ 512*r.1 = 121*r.2)) = some true ∧
    solveParity (coupled true) = some true :=
  ⟨rfl,rfl,rfl,rfl⟩

private def privateName : Query := ([⟨[0,2],true⟩],[[(0,true),(1,true)]])

theorem a_name_used_only_by_the_removed_equation_keeps_its_two_slices :
    ((paritySurvival privateName).map fun r => decide (0 < r.2 ∧ 4*r.1 = 3*r.2)) = some true :=
  rfl

private def opposed : Query := ([⟨[0,1],false⟩],[[(0,true),(1,true)],[(0,false),(1,false)]])

theorem the_restored_phase_can_have_zero_accepting_assignments :
    ((paritySurvival opposed).map fun r => decide (0 < r.2 ∧ r.1 = 0)) = some true ∧
    solveParity opposed = some false :=
  ⟨rfl,rfl⟩

private def source : CNF Nat :=
  AffineCertificate.rows (0,1,10,false) ++ AffineCertificate.rows (10,2,11,false) ++
    AffineCertificate.rows (11,3,4,true) ++
    (List.range 5).map (fun x => [(x,true),(x+5,true),(x+5,true)])

theorem raw_3sat_can_expose_the_single_link_after_projection :
    (source.all fun c => decide (c.length = 3)) = true ∧
    (paritySource source).1.length = 1 ∧
    solveRanked (paritySource source) = none ∧
    solveParity (paritySource source) = some true ∧
    solveParityCNF source = some true := by decide +kernel

#eval solveRankedCNF source

private def doubleCoupled : Query := ([⟨[0,1,2,3,4],true⟩,⟨[5,6,7,8,9],true⟩],leaves)

theorem two_shared_equations_can_defeat_all_single_row_cuts :
    paritySurvival doubleCoupled = none ∧ AffineClauseVolume.Satisfiable doubleCoupled := by
  refine ⟨rfl,fun _ => true,?_,rfl⟩
  intro row used
  simp only [doubleCoupled,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> rfl

#print axioms factor_parity_moment
#print axioms slice_fraction_exact
#print axioms phase_profile_exact
#print axioms parity_blend_exact
#print axioms parity_survival_exact
#print axioms parity_survival_poly
#print axioms solve_parity_cnf_exact
#print axioms solve_parity_cnf_poly
#print axioms one_shared_parity_resolves_the_five_binary_clauses
#print axioms a_name_used_only_by_the_removed_equation_keeps_its_two_slices
#print axioms the_restored_phase_can_have_zero_accepting_assignments
#print axioms raw_3sat_can_expose_the_single_link_after_projection
#print axioms two_shared_equations_can_defeat_all_single_row_cuts

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
