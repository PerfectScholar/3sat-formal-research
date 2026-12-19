import ResidualCyclicWindowDegreeTwoBatchNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)

set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

/-- Each private variable has mixed-width occurrences and the local projection is a disjunction. -/
def mixed (k : Nat) : Formula :=
  (List.range k).flatMap fun i => [[(i+2,true),(0,true)],[(i+2,false),(0,true),(1,true)]]

def rejectedAnchors : Formula := [[(0,false)],[(1,false)]]

def noLowDegree : Formula :=
  [[(0,true),(1,true),(2,true)],[(0,false),(1,true),(3,true)],
    [(0,true),(2,false),(3,true)],[(1,false),(2,true),(3,false)]]

theorem one_key_control :
    (selected (mixed 8)).length = 8 ∧ (keys (mixed 8) (selected (mixed 8))).length = 1 ∧
      project (mixed 8) = [[(0,true),(1,true)]] := by decide +kernel

theorem no_low_degree_control : eligible noLowDegree = [] ∧ project noLowDegree = noLowDegree := by
  exact ⟨by decide +kernel,project_fixed.mpr (by decide +kernel)⟩

def control (pins : Formula) : CopyQuery := presentCopies (mixed 8 ++ pins)

theorem no_head_collapse (pins : Formula) (empty : pins = [] ∨ pins = rejectedAnchors) :
    ScheduleAnchors.collapse (wireQuotient (control pins)) = wireQuotient (control pins) := by
  rcases empty with rfl | rfl <;> decide +kernel

theorem decides_controls :
    degreeTwoFirst 0 (control []) = some true ∧
      degreeTwoFirst 0 (control rejectedAnchors) = some false := by decide +kernel


def reorder (c : Clause Nat) : Clause Nat :=
  match c with
  | [u,v,x] => [x,u,v]
  | _ => c

def rotated (k : Nat) : CopyQuery := presentCopies ((ScheduleAnchors.family k).map reorder)

#eval ((selected (mixed 8)).length, (keys (mixed 8) (selected (mixed 8))).length, project (mixed 8))
#eval (copyCertificate (rotated 8), (project (wireQuotient (rotated 8))).length,
  ScheduleAnchors.headFirst 0 (rotated 8), degreeTwoFirst 0 (rotated 8))
#eval (ScheduleAnchors.headFirst 0 (control []),degreeTwoFirst 0 (control []))
#eval (ScheduleAnchors.headFirst 0 (control rejectedAnchors),degreeTwoFirst 0 (control rejectedAnchors))

#print axioms one_key_control
#print axioms no_low_degree_control
#print axioms no_head_collapse
#print axioms decides_controls

end CanonicalResidual.SettledCutBarriers.CyclicWindow.DegreeTwoBatch
