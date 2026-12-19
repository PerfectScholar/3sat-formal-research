import ResidualCNFParityEliminationMatchingDeficitNative
import ResidualCNFParityEliminationMatchingComponentHallControls

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit

open Cslib.Logic.PL
open CanonicalResidual.ConflictTransversal
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit

set_option maxHeartbeats 4900000
set_option maxRecDepth 14000

private theorem run_of_measured {f : CNF Nat} (width : WidthThree f)
    (small : SmallComponents (guarded f)) (k d : Nat)
    (size : measure (compiledInput (guarded f)) k = some d) :
    deficitProbe k (guarded f) = some (search (compiledInput (guarded f)) d) := by
  rw [deficitProbe_on_small (guarded_shape _) (guarded_ready width)
    (guarded_menus_width width) small,CanonicalResidual.ChoiceCapacity.Transversal.Deficit.solve,size]
  rfl

theorem same_labels_deficit_one :
    measure (compiledInput (guarded unitsWithExit)) 1 = some 1 ∧
      measure (compiledInput (guarded oppositeUnits)) 1 = some 1 := by
  constructor <;> decide +kernel

theorem matched_deficit_zero_declines :
    deficitProbe 0 (guarded unitsWithExit) = none ∧ deficitProbe 0 (guarded oppositeUnits) = none := by
  constructor <;> decide +kernel

theorem matched_deficit_one_decides :
    deficitProbe 1 (guarded unitsWithExit) = some true ∧
      deficitProbe 1 (guarded oppositeUnits) = some false := by
  obtain ⟨smallPositive,smallNegative,_⟩ := pathControls_same_matching_instance
  have first := run_of_measured width_controls.1 smallPositive 1 1 same_labels_deficit_one.1
  have second := run_of_measured width_controls.2 smallNegative 1 1 same_labels_deficit_one.2
  have accept := (deficitProbe_sound first).mpr pathControl_matching_can_miss.2
  have reject := Bool.eq_false_iff.mpr
    (fun yes => pathControl_matching_refusal_can_be_unsat.2 ((deficitProbe_sound second).mp yes))
  rw [accept] at first
  rw [reject] at second
  exact ⟨first,second⟩

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit
