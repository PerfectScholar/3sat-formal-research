import ResidualScopeGuardManyChains
import BinaryCoreBarrier

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains.Examples

open Cslib.Logic.PL GuardedCoreProjection BoundaryStates

/-- Keep the order clause, and block the middle cut when the external literal is false. -/
def middleGate : CNF Nat := [link 0,[(first 0,true),(last 0,false),(original 0,true)]]

private def early (v : Nat) : Bool := v == 1 || v == 2
private def late (_ : Nat) : Bool := false
private def acceptedMiddle (v : Nat) : Bool := v == 0 || v == 2

def rejectedMiddle (v : Nat) : Bool := majority (early v) (late v) (acceptedMiddle v)

theorem midpoint_majority_gap :
    middleGate.eval early = true ∧ middleGate.eval late = true ∧
    middleGate.eval acceptedMiddle = true ∧ (link 0).eval rejectedMiddle = true ∧
    middleGate.eval rejectedMiddle = false := by
  decide +kernel

theorem midpoint_no_binary_projection (g : CNF Nat) (width : ∀ c ∈ g, c.length ≤ 2) :
    ¬ ∀ a, Projects g [0,1,2] a ↔ middleGate.eval a = true := by
  intro exactProjection
  obtain ⟨a,b,c,_,bad⟩ := midpoint_majority_gap
  have closed := BinaryCoreSummary.projected_majority g [0,1,2] width
  have hit : Projects g [0,1,2] rejectedMiddle := closed _ _ _
    ((exactProjection early).mpr a) ((exactProjection late).mpr b) ((exactProjection acceptedMiddle).mpr c)
  exact Bool.false_ne_true (bad.symm.trans ((exactProjection rejectedMiddle).mp hit))

end CanonicalResidual.PinSummary.ExteriorScope.GuardManyChains.Examples
