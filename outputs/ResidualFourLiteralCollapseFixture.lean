import ResidualFourLiteralCollapseNative
import ResidualFourLiteralReturnFixture
import ResidualWidthFreePivot

namespace CanonicalResidual.FourLiteralCollapse.Fixture

open Cslib.Logic.PL
open FourLiteralReturn.Fixture (source)

def framed (opposes phase : Bool) : CNF Nat := source opposes ++ [[(0,phase)]]

theorem separate_pivots_decline (phase : Bool) :
    BoundedPivot.admissible (framed true phase,4) = false ∧
    BoundedPivot.admissible (framed true phase,5) = false := by
  cases phase <;> decide +kernel

theorem joint_shape (phase : Bool) :
    (projected (framed true phase) 4 5).length = 2 ∧
    [(0,phase)] ∈ projected (framed true phase) 4 5 ∧
    withinThree (projected (framed true phase) 4 5) = true := by
  cases phase <;> decide +kernel

theorem sign_control (phase : Bool) :
    (projected (framed false phase) 4 5).length = 3 ∧
    withinThree (projected (framed false phase) 4 5) = false := by
  cases phase <;> decide +kernel

theorem joint_candidate (phase : Bool) :
    admits (framed true phase) (4,5) = true ∧ admits (framed false phase) (4,5) = false := by
  cases phase <;> decide +kernel

theorem scan_reduces (phase : Bool) : (reduce (framed true phase)).length < (framed true phase).length := by
  cases phase <;> decide +kernel

private def rowsAt (p : Nat) (opposes : Bool) : CNF Nat :=
  [[(p,true),(2,opposes),(3,true)],[(p,true),(2,opposes),(4,true)],
    [(p,false),(5,true),(6,true)],[(p,false),(7,true),(8,true)],[(p,false),(9,true),(10,true)]]

def overlapping (opposes : Bool) : CNF Nat := rowsAt 0 true ++ rowsAt 1 (!opposes)

theorem width_free_rejects (opposes : Bool) :
    WidthFreePivot.eligible (overlapping opposes,0) = false ∧
    WidthFreePivot.eligible (overlapping opposes,1) = false := by
  cases opposes <;> decide +kernel

theorem temporary_growth (opposes : Bool) :
    (BoundedPivot.output (overlapping opposes,0)).length = 11 ∧
    (BoundedPivot.output (BoundedPivot.output (overlapping opposes,0),1)).length = 12 := by
  cases opposes <;> decide +kernel

theorem shared_batch : (projected (overlapping true) 0 1).length = 6 ∧
    admits (overlapping true) (0,1) = true ∧ admits (overlapping false) (0,1) = false := by
  decide +kernel

def fullQuartic : CNF Nat :=
  let bits := [false,true]
  bits.flatMap fun a => bits.flatMap fun b => bits.flatMap fun c => bits.map fun d =>
    [(0,a),(1,b),(2,c),(3,d)]

theorem compact_can_grow : fullQuartic.length = 16 ∧ (compact fullQuartic).length = 32 := by
  decide +kernel

end CanonicalResidual.FourLiteralCollapse.Fixture
