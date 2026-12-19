import ResidualGuardAlignmentNative
import ResidualGuardAlignedRecovery
import ResidualGuardOrientation
import ResidualUniqueAutarkyNative

/-! A remaining orientation counterexample and the complexity of the reoriented residual range. -/
namespace CanonicalResidual.GuardAlignment

open Cslib.Logic.PL Cslib.Complexity

theorem includes_earlier_deletions (f : CNF Nat) : (step f).Sublist (GuardDiscovery.step f) := by
  by_cases safe : GuardDiscovery.safe f = true
  · simp only [step,selected,AutarkyProfile.erase_append,certified,GuardDiscovery.step,ite_eq_left safe]
    exact UniformAutarky.erase_sublist _ _
  · simpa only [GuardDiscovery.step,ite_eq_right safe] using step_sublist f

def orientationCounterexample : CNF Nat := [
  [(3,false),(5,false),(6,true)], [(0,false),(4,true),(6,true)],
  [(2,true),(4,true),(5,true)], [(1,false),(3,true),(4,true)],
  [(0,true),(2,false),(3,false)], [(1,true),(3,true),(5,true)],
  [(3,true),(4,false),(5,true)]
]

set_option maxHeartbeats 3000000 in
theorem earlier_fixture_recovered :
    step GuardDiscovery.orientationExample = [] ∧
    step (PolarityChange.formula (fun _ => true) GuardDiscovery.orientationExample) = [] := by
  decide

set_option maxHeartbeats 3000000 in
theorem orientation_still_matters :
    step orientationCounterexample = [] ∧
    step (PolarityChange.formula (fun _ => true) orientationCounterexample) =
      PolarityChange.formula (fun _ => true) orientationCounterexample ∧
    ((PolarityChange.formula (fun _ => true) orientationCounterexample).Satisfiable ↔
      orientationCounterexample.Satisfiable) := by
  refine ⟨?_,?_,PolarityChange.formula_sat ..⟩
  · decide
  · decide

open AutarkyProfile.UniqueBlocks
attribute [local irreducible] image

theorem aligned_range_npHard :
    NPHard encCNF {g | (∃ f, g = step (image (BinaryLookahead.reduce f))) ∧ g ∈ ThreeSAT} :=
  GuardDiscovery.hard_of_recovery step image step_poly image_poly step_sat image_sat step_sublist
    (fun _ => image_shape)

end CanonicalResidual.GuardAlignment

#print axioms CanonicalResidual.GuardAlignment.earlier_fixture_recovered
#print axioms CanonicalResidual.GuardAlignment.orientation_still_matters
#print axioms CanonicalResidual.GuardAlignment.aligned_range_npHard
