import ResidualHornSharedProductFactoredTransversalTriangleParityRepairPureNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass

open Cslib.Logic.PL
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)

set_option maxRecDepth 40000
set_option maxHeartbeats 14000000

private def triples : Equations := [⟨[0,1,2],false⟩,⟨[3,4,5],false⟩,⟨[6,7,8],false⟩]

private def overlaps : CNF Nat :=
  [[(0,true),(3,true),(6,true)],[(1,true),(4,true),(7,true)],
   [(0,true),(5,true),(8,true)],[(1,true),(5,true),(6,true)],[(0,true),(1,true),(2,true)]]

private def cascade : Query := (triples,overlaps)

theorem removing_one_defect_can_clear_other_defects_later :
    solveSharedParity cascade = none ∧ (repairFrame cascade).length = 7 ∧
      (PureSweep.sweep (repairFrame cascade)).length = 6 ∧
      ((PureSweep.sweep^[2]) (repairFrame cascade)).length = 2 ∧
      ((PureSweep.sweep^[3]) (repairFrame cascade)).length = 0 ∧
      solvePureRepair cascade = some true := by decide +kernel

private def raw : CNF Nat :=
  AffineCertificate.rows (0,1,2,false) ++ AffineCertificate.rows (3,4,5,false) ++
    AffineCertificate.rows (6,7,8,false) ++ overlaps

theorem raw_cascade_has_a_width_three_model :
    raw.length = 17 ∧ (raw.all fun r => decide (r.length = 3)) = true ∧ raw.Satisfiable := by
  refine ⟨rfl,rfl,fun v => !([2,3,7].contains v),rfl⟩

private def paired : Equations := [⟨[0,1],true⟩,⟨[2,3],true⟩,⟨[4,5],true⟩]

private def sameSupport (conflict : Bool) : Query :=
  (paired, [[(0,true),(2,true)],[(1,true),(3,true)],[(0,true),(4,true)],[(1,true),(5,true)]] ++
    (if conflict then [[(0,true),(3,true)],[(1,true),(2,true)]] else []))

theorem persistent_binary_overlap_has_definite_opposite_answers :
    solveSharedParity (sameSupport false) = none ∧ solveSharedParity (sameSupport true) = none ∧
      (closedRepairFrame (sameSupport false)).length = 7 ∧ (closedRepairFrame (sameSupport true)).length = 9 ∧
      solvePureRepair (sameSupport false) = some true ∧ solvePureRepair (sameSupport true) = some false := by
  decide +kernel

private def triangle : Query :=
  (triples, (List.range 3).flatMap fun i =>
    [[(i,true),(i+3,true)],[(i+3,true),(i+6,true)],[(i,true),(i+6,true)]])

theorem a_defect_triangle_can_remain_above_width_two :
    closedRepairFrame triangle = repairFrame triangle ∧ solvePureRepair triangle = none ∧
      Satisfiable triangle := by
  refine ⟨by decide +kernel,by decide +kernel,fun v => !([0,4,8].contains v),?_,rfl⟩
  intro row used
  simp only [triangle,triples,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> rfl

#guard PureSweep.prepare raw == raw
#guard (paritySource raw).1.length == 3
#guard (paritySource raw).2.length == 5
#guard solveSharedParity (paritySource raw) == none
#guard (repairFrame (paritySource raw)).length == 7
#guard (PureSweep.sweep (repairFrame (paritySource raw))).length == 6
#guard ((PureSweep.sweep^[2]) (repairFrame (paritySource raw))).length == 2
#guard (closedRepairFrame (paritySource raw)).isEmpty
#guard solvePureRepair (paritySource raw) == some true
#guard solvePureRepairCNF raw == some true
#eval ((PureSweep.prepare raw).length,(repairFrame (paritySource raw)).length,
  (closedRepairFrame (paritySource raw)).length,solveSharedParity (paritySource raw),solvePureRepairCNF raw)
#eval (solvePureRepair (sameSupport false),solvePureRepair (sameSupport true),solvePureRepair triangle)

#print axioms repair_frame_exact
#print axioms closed_repair_frame_exact
#print axioms closed_frame_maximal
#print axioms closed_frame_uses_both_banks
#print axioms repair_frame_poly
#print axioms closed_repair_frame_poly
#print axioms solve_pure_repair_exact
#print axioms solve_pure_repair_cnf_exact
#print axioms solve_pure_repair_cnf_poly
#print axioms removing_one_defect_can_clear_other_defects_later
#print axioms raw_cascade_has_a_width_three_model
#print axioms persistent_binary_overlap_has_definite_opposite_answers
#print axioms a_defect_triangle_can_remain_above_width_two

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass
