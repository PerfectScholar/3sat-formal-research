import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPruningNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL
open AffineClauseVolume (Query Satisfiable)

set_option maxRecDepth 40000
set_option maxHeartbeats 13000000

private def harmlessSharing : Query := ([],[[(0,true)],[(0,true)]])

private def equivalentRows : Query :=
  ([⟨[0,1],false⟩,⟨[2,3],true⟩],[[(0,false),(2,true)],[(2,true),(0,false)]])

theorem equivalent_shared_rows_need_only_one_match :
    solveParityDefects equivalentRows = none ∧ (repairCore equivalentRows).length = 2 ∧
      (trimmedParityQuery equivalentRows).2.length = 1 ∧ solveSharedParity equivalentRows = some true := by
  decide +kernel

theorem repeated_literal_does_not_pay_for_its_clause :
    paidByRepair [[0,1]] [(0,true),(0,true)] = false ∧
      paidByRepair [[0,1]] [(0,true),(1,true)] = true := by decide

private def repetitionConflict : Query := ([⟨[0,1],true⟩],[[(0,true),(0,true)],[(1,true)]])

theorem treating_repeated_names_as_distinct_would_hide_a_conflict :
    solveParityDefects repetitionConflict = none ∧ (repairCore repetitionConflict).length = 2 ∧
      solveSharedParity repetitionConflict = some false ∧ ¬ Satisfiable repetitionConflict := by
  have no : solveSharedParity repetitionConflict = some false := by decide +kernel
  exact ⟨rfl,rfl,no,fun h => Bool.false_ne_true ((solve_shared_parity_exact no).mpr h)⟩

private def persistentSharing : Query :=
  ([⟨[0,1],true⟩,⟨[2,3],true⟩,⟨[4,5],true⟩],
    [[(0,true),(2,true)],[(0,true),(3,true)],[(0,true),(4,true)],[(0,true),(5,true)]])

theorem distinct_shared_rows_can_still_defeat_injective_matching :
    (trimmedParityQuery persistentSharing).2.length = 4 ∧
      solveSharedParity persistentSharing = none ∧ parityDefectMatch persistentSharing = false ∧
      Satisfiable persistentSharing := by
  refine ⟨rfl,rfl,rfl,fun v => v % 2 == 0,?_,rfl⟩
  intro row used
  simp only [persistentSharing,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

private def raw : CNF Nat :=
  AffineCertificate.rows (0,1,20,false) ++ AffineCertificate.rows (20,2,21,false) ++
    AffineCertificate.rows (21,3,4,false) ++
    AffineCertificate.rows (5,6,22,false) ++ AffineCertificate.rows (22,7,23,false) ++
    AffineCertificate.rows (23,8,9,false) ++
    AffineCertificate.rows (10,11,24,false) ++ AffineCertificate.rows (24,12,25,false) ++
    AffineCertificate.rows (25,13,14,false) ++
    (List.range 5).map (fun x => [(x,true),(x+5,true),(x+10,true)]) ++
    [[(0,true),(1,true),(5,true)],[(0,true),(2,true),(10,true)],
     [(0,true),(3,true),(11,true)],[(0,true),(4,true),(6,true)]]

theorem raw_overlap_control_has_a_model :
    raw.length = 45 ∧ (raw.all fun r => decide (r.length = 3)) = true ∧ raw.Satisfiable := by
  refine ⟨rfl,rfl,fun v => !([1,7,13,21,22,23,24].contains v),rfl⟩

#guard solveParityDefects harmlessSharing == none
#guard solveSharedParity harmlessSharing == some true
#guard (paritySource raw).1.length == 3
#guard (paritySource raw).2.length == 9
#guard solveParityDefects (paritySource raw) == none
#guard (repairCore (paritySource raw)).length == 5
#guard solveSharedParity (paritySource raw) == some true
#guard solveSharedParityCNF raw == some true
#eval ((repairCore equivalentRows).length,(trimmedParityQuery equivalentRows).2.length,
  solveSharedParity equivalentRows,solveSharedParity repetitionConflict)
#eval ((paritySource raw).1.length,(paritySource raw).2.length,(repairCore (paritySource raw)).length,
  solveParityDefects (paritySource raw),solveSharedParityCNF raw,solveSharedParity persistentSharing)

#print axioms canonical_parity_repair
#print axioms paid_by_repair_has_true_literal
#print axioms parity_repair_pruning_exact
#print axioms trimmed_parity_query_exact
#print axioms solve_shared_parity_exact
#print axioms repair_ready_poly
#print axioms repair_core_poly
#print axioms trimmed_parity_query_poly
#print axioms solve_shared_parity_cnf_exact
#print axioms solve_shared_parity_cnf_poly
#print axioms equivalent_shared_rows_need_only_one_match
#print axioms repeated_literal_does_not_pay_for_its_clause
#print axioms treating_repeated_names_as_distinct_would_hide_a_conflict
#print axioms distinct_shared_rows_can_still_defeat_injective_matching
#print axioms raw_overlap_control_has_a_model

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
