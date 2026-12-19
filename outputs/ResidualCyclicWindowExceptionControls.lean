import ResidualCyclicWindowExceptionNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow

open Cslib.Logic.PL
open CanonicalResidual.NAE.LowOccurrence (Formula)
open CommonNeighbors

set_option maxRecDepth 25000
set_option maxHeartbeats 75000000

theorem prepended_on_layout {n : Nat} {ren : Nat ↪ Nat} {f : Formula}
    (layout : Layout n ren f) (r : Clause Nat) :
    ∃ answer, extraProbe (r :: f) = some answer := by
  exact extraProbe_total (f := r :: f) (i := 0) (by simp) layout

def chordFixture : Formula := [(0,false),(6,true),(10,false)] :: circulant 17

theorem chord_old_declines : cycleProbe chordFixture = none := by
  decide

theorem chord_new_accepts : extraProbe chordFixture = some true := by
  decide

theorem shared_boundary_controls :
    let localRows : Formula := [[(0,false)],[(4,false)],[(1,true),(2,false)]]
    let order := List.range 8
    inspectExtra ([(0,true),(4,true)],localRows) order = some false ∧
    inspectExtra ([(0,true),(4,false)],localRows) order = some true ∧
    inspectExtra ([(0,true),(9,true)],localRows) order = some true := by
  decide

#print axioms prepended_on_layout
#print axioms chord_old_declines
#print axioms chord_new_accepts
#print axioms shared_boundary_controls

end CanonicalResidual.SettledCutBarriers.CyclicWindow
