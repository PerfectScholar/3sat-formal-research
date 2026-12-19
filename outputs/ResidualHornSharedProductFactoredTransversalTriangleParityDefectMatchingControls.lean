import ResidualHornSharedProductFactoredTransversalTriangleParityDefectMatchingNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL
open AffineClauseVolume (Query Satisfiable)

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def coupled (phase : Bool) : Query :=
  ([⟨[0,1,2,3,4],phase⟩,⟨[5,6,7,8,9],phase⟩,⟨[10,11,12,13,14],phase⟩],
    (List.range 5).map fun x => [(x,true),(x+5,true),(x+10,true)])

#guard (dualParitySurvival (coupled true)).isNone
#guard solveParityDefects (coupled true) == some true
#guard solveParityDefects (coupled false) == some true

private def signedConflict : Query := ([⟨[0,1],false⟩],[[(0,false)],[(1,true)]])
private def signedRepair : Query := ([⟨[0,1],false⟩],[[(0,false)],[(1,true),(2,false)]])

theorem parity_matching_can_certify_both_signed_outcomes :
    solveParityDefects signedConflict = some false ∧ solveParityDefects signedRepair = some true ∧
      ¬ Satisfiable signedConflict ∧ Satisfiable signedRepair := by
  have no : solveParityDefects signedConflict = some false := rfl
  have yes : solveParityDefects signedRepair = some true := by decide +kernel
  exact ⟨no,yes,fun sat => Bool.false_ne_true ((solve_parity_defects_exact no).mpr sat),
    (solve_parity_defects_exact yes).mp rfl⟩

private def shared : Query := ([],[[(0,true)],[(0,true)]])

theorem sharing_one_literal_invalidates_the_injective_reduction :
    solveParityDefects shared = none ∧ parityDefectMatch shared = false ∧ Satisfiable shared := by
  exact ⟨rfl,rfl,fun _ => true,by simp [shared,AffineSystem.Holds],rfl⟩

private def emptyConflict : Query := ([⟨[],true⟩],[])

theorem empty_parity_demand_means_unsatisfiable : solveParityDefects emptyConflict = some false := rfl

private def raw : CNF Nat :=
  AffineCertificate.rows (0,1,20,false) ++ AffineCertificate.rows (20,2,21,false) ++
    AffineCertificate.rows (21,3,4,true) ++
    AffineCertificate.rows (5,6,22,false) ++ AffineCertificate.rows (22,7,23,false) ++
    AffineCertificate.rows (23,8,9,true) ++
    AffineCertificate.rows (10,11,24,false) ++ AffineCertificate.rows (24,12,25,false) ++
    AffineCertificate.rows (25,13,14,true) ++
    (List.range 5).map (fun x => [(x,true),(x+5,true),(x+10,true)])

theorem raw_three_links_have_a_width_three_satisfying_assignment :
    raw.length = 41 ∧ (raw.all fun c => decide (c.length = 3)) = true ∧ raw.Satisfiable := by
  refine ⟨rfl,rfl,fun v => !(v == 20 || v == 22 || v == 24),?_⟩
  rfl

#guard (paritySource raw).1.length == 3
#guard parityDefectReady (paritySource raw)
#guard solveParityDefects (paritySource raw) == some true
#guard solveParityDefectsCNF raw == some true
#eval ((dualParitySurvival (coupled true)).isNone,solveParityDefects (coupled true),solveParityDefects (coupled false),
  solveParityDefects signedConflict,solveParityDefects signedRepair,solveParityDefectsCNF raw)

#print axioms occurrence_match_exact
#print axioms occurrence_matchable_iff
#print axioms parity_defect_match_exact
#print axioms solve_parity_defects_exact
#print axioms parity_defect_ready_poly
#print axioms parity_defect_match_poly
#print axioms solve_parity_defects_poly
#print axioms solve_parity_defects_cnf_exact
#print axioms solve_parity_defects_cnf_poly
#print axioms parity_matching_can_certify_both_signed_outcomes
#print axioms sharing_one_literal_invalidates_the_injective_reduction
#print axioms empty_parity_demand_means_unsatisfiable
#print axioms raw_three_links_have_a_width_three_satisfying_assignment

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
