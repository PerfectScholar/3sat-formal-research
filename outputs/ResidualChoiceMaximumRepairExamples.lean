import ResidualChoiceMaximumRepairTargets
import ResidualChoiceReservationPrefixesExamples

namespace CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair

open ConflictTransversal ConflictTransversal.ClassRelaxation
open ReservationPrefixes (depthThree depthThree_shape depthThree_satisfiable)

private def mark (i slot c : Nat) : Mark := (i,((i,slot),Sum.inl c))

private def completes : Targets OptionLabel :=
  [mark 0 0 3,mark 1 0 2,mark 4 0 4,mark 5 1 1]

private def fails : Targets OptionLabel :=
  [mark 0 2 1,mark 1 0 2,mark 4 0 4,mark 5 0 3]

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem same_rows_colors_opposite_completions :
    let q := labeled depthThree
    completes.map Prod.fst = fails.map Prod.fst ∧
      (completes.map (fun t => t.2.2)).toFinset = (fails.map (fun t => t.2.2)).toFinset ∧
      verifyMaximum q completes = true ∧ verifyMaximum q fails = true ∧
      check q completes = true ∧ check q fails = false ∧
      localCheck q completes = true ∧ localCheck q fails = false := by
  dsimp only
  have measured : measure (labeled depthThree) (labeled depthThree).1.1.length = some 3 := by
    decide +kernel
  simp only [verifyMaximum,measured]
  decide +kernel

set_option maxRecDepth 4096 in
theorem some_maximum_matching_cannot_extend :
    let q := labeled depthThree
    HasTransversal q.1 ∧ ∃ m : Matching (system q depthThree_shape),
      (∀ other : Matching (system q depthThree_shape), other.colors.card ≤ m.colors.card) ∧
      ¬ ∃ pick, Valid (system q depthThree_shape) pick ∧ Extends m pick := by
  have bad := same_rows_colors_opposite_completions.2.2.2
  obtain ⟨m,encoded,largest⟩ := decoded_maximum depthThree_shape bad.1
  refine ⟨depthThree_satisfiable,m,largest,?_⟩
  intro extended
  have yes := (check_maximum_exact encoded largest).mpr extended
  exact Bool.false_ne_true (bad.2.2.1.symm.trans yes)

end CanonicalResidual.ChoiceCapacity.Transversal.Deficit.MaximumRepair
