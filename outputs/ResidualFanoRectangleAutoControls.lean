import ResidualFanoRectangleAutoNative
import ResidualFanoRectangleControls

namespace CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto.Controls

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth
open Rectangle.Controls (crossBlock k)

set_option maxHeartbeats 2900000
set_option maxRecDepth 9500

def pinned : CNF Nat := [[(0,false)],[(1,false)],[(4,false)]] ++ crossBlock

theorem automatic_cross_block_opposite_decisions :
    run crossBlock = some true ∧ run pinned = some false := by
  have supplied := Rectangle.Controls.raw_cross_block_opposite_decisions
  exact ⟨run_preserves_core (k := k) (by decide +kernel) supplied.1,
    run_preserves_core (k := k) (f := pinned) (by decide +kernel) supplied.2⟩

def first : CNF Nat := source [] ((0,1,2),3) ([4],[5],[6])
def second : CNF Nat := source [] ((10,11,12),13) ([14],[15],[16])
def twoDisjoint : CNF Nat := first ++ second

theorem separate_decisions : run first = some true ∧ run second = some true := by
  have empty : LocalBinary.Binary [] := fun _ h => (List.not_mem_nil h).elim
  obtain ⟨a,firstRun,firstExact⟩ := run_family_decided empty ((0,1,2),3) (ports := ([4],[5],[6]))
    (by decide +kernel)
  obtain ⟨b,secondRun,secondExact⟩ := run_family_decided empty ((10,11,12),13) (ports := ([14],[15],[16]))
    (by decide +kernel)
  have satA : first.Satisfiable := ⟨fun v => decide (v < 4),by decide +kernel⟩
  have satB : second.Satisfiable := ⟨fun v => decide (v < 14),by decide +kernel⟩
  exact ⟨firstRun.trans (congrArg some (firstExact.mpr satA)),secondRun.trans (congrArg some (secondExact.mpr satB))⟩

theorem two_disjoint_rectangles_escape_one_fold : twoDisjoint.Satisfiable ∧ run twoDisjoint = none := by
  have yes : twoDisjoint.Satisfiable :=
    ⟨fun v => decide (v < 4 ∨ (10 ≤ v ∧ v < 14)),by decide +kernel⟩
  exact ⟨yes,by decide +kernel⟩

end CanonicalResidual.NAE.FanoIndex.Overlap.Components.Rectangle.Auto.Controls
