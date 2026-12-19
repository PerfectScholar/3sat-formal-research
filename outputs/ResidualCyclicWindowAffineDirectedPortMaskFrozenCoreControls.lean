import ResidualCyclicWindowAffineDirectedPortMaskFrozenCoreNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineClauseVolume (Satisfiable)

def common : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],[(0,true),(2,true),(3,true)]]

def positive : CNF Nat := common ++ [[(0,true),(1,true),(2,true)]]

def negative : CNF Nat := common ++ [[(1,true),(2,true),(3,true)]]

theorem positive_shape : ExactPositive positive := by
  simp [ExactPositive,positive,common]

theorem negative_shape : ExactPositive negative := by
  simp [ExactPositive,negative,common]

theorem same_binary_core :
    (compile (build positive) pivot).2.toFinset = (compile (build negative) pivot).2.toFinset := by
  rw [compiled_core positive_shape.1,compiled_core negative_shape.1]
  decide

theorem six_binary_each :
    (compile (build positive) pivot).2.length = 6 ∧
      (compile (build negative) pivot).2.length = 6 := by
  rw [compiled_core positive_shape.1,compiled_core negative_shape.1]
  decide

theorem opposite_masks :
    Satisfiable (compile (build positive) pivot) ∧ ¬ Satisfiable (compile (build negative) pivot) := by
  refine ⟨(compiled_exact positive_shape).mpr ⟨fun v => v == 0,rfl⟩,?_⟩
  intro bad
  obtain ⟨a,h⟩ := (compiled_exact negative_shape).mp bad
  cases h₀ : a 0 <;> cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₃ : a 3 <;>
    simp [negative,common,Clause.evalOne,Literal.eval,h₀,h₁,h₂,h₃] at h

theorem common_source_models :
    FrozenPositive (build positive) ∧ FrozenPositive (build negative) :=
  ⟨build_frozen positive_shape.1,build_frozen negative_shape.1⟩

#print axioms same_binary_core
#print axioms six_binary_each
#print axioms opposite_masks
#print axioms common_source_models

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.FrozenCore.Controls
