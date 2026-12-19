import ResidualAffineCoverGuardResynthesizeTriangleNative
import ResidualAffineCoverGuardResynthesizeControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Controls

open Cslib.Logic.PL Cslib.Complexity
open Linear (query Nonzero)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding
  (Shape)

set_option maxRecDepth 11000
set_option maxHeartbeats 2000000

def serialPrefix : CNF Nat := (serial false).take 2

theorem serial_has_triangle : ¬ NoTriangle (serial false) := by
  intro no
  let c : Clause Nat := [(1,true),(2,true),(3,true)]
  let d : Clause Nat := [(3,false),(4,true),(5,true)]
  let e : Clause Nat := [(5,false),(1,true),(6,true)]
  have impossibleEqual := no c (by decide +kernel) d (by decide +kernel) e (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    3 (by decide +kernel) 5 (by decide +kernel) 1 (by decide +kernel)
  exact (by decide : ¬ (3 = (5 : Nat) ∨ 5 = 1 ∨ 1 = 3)) impossibleEqual

theorem serialPrefix_shape : Shape serialPrefix ∧ Nonzero serialPrefix := by
  unfold Shape HornPair.LinearThree NoTriangle Nonzero
  decide +kernel

theorem same_guard_after_dropping_the_triangle :
    quietFind serialPrefix = none ∧
      impossible (query serialPrefix) serialGuard = false ∧
      impossible (query (serial false)) serialGuard = true := by
  exact ⟨(quietFind_exact _).trans (find_shift_none_triangle serialPrefix_shape.1),
    by decide +kernel,second_row_needs_the_first.2.2.1⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.Controls
