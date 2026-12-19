import ResidualChoiceCapacityNative
import ResidualChoiceCapacityTransversal

namespace CanonicalResidual.ChoiceCapacity

private def initial : List Nat := [0,1,0]

private def targets : Targets Nat := [(0,1),(1,2),(2,0)]

theorem repair_recovers_an_earlier_target :
    missing id initial (0,1) = false ∧
    step id targets initial = [0,2,0] ∧
    missing id (step id targets initial) (0,1) = true ∧
    repair id targets initial = [1,2,0] := by
  decide +kernel

theorem repair_keeps_already_covered_colors :
    repair id ([(0,1),(1,0)] : Targets Nat) initial = initial := by
  decide +kernel

end CanonicalResidual.ChoiceCapacity
