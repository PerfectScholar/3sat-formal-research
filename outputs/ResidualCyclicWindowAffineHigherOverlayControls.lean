import ResidualCyclicWindowAffineHigherOverlaySolver
import ResidualCyclicWindowAffinePathOrderControls

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin
open AffineAbsorption (State)
open AffineClauseVolume (Satisfiable)
open PathOrder.Controls (hiddenThird)

set_option maxHeartbeats 6300000
set_option maxRecDepth 17000

def cutSplit (s : State) (past : List Nat) : Nat × Nat :=
  ((pairCut s past).length,(higherCut s past).length)

def preparedRanks (s : State) : Option (List Nat) :=
  let p := prepare s
  p.2.map fun gs => (List.range (gs.length+1)).map fun i =>
    (CutStream.cutRows p.1.1 (gs.take i).flatten).length

theorem hidden_third_minimum :
    (higher (hiddenThird false)).length = 0 ∧ (higher (hiddenThird true)).length = 1 := by
  decide +kernel

theorem crossing_row_may_add_nothing :
    ((higher (hiddenThird true)).filter (PathOrder.crosses [0])).length = 1 ∧
      cutSplit (hiddenThird true) [0] = (1,0) ∧
      cutSplit (hiddenThird true) [0,1] = (0,1) := by
  decide +kernel

def tripleRows (bad : Bool) : Rows :=
  [⟨[0,1,2],bad⟩,⟨[3,4,5],false⟩,⟨[6,7,8],false⟩]

def tripleBatch (interleave bad : Bool) : State :=
  let ns := if interleave then [0,3,6,1,4,7,2,5,8] else [0,1,2,3,4,5,6,7,8]
  (tripleRows bad,ns.map fun v => [(v,false)])

theorem batch_pair_empty (interleave bad : Bool) : pairBoard (tripleBatch interleave bad) = [] := by
  cases interleave <;> cases bad <;> decide +kernel

theorem batch_overlay_three (interleave bad : Bool) : (higher (tripleBatch interleave bad)).length = 3 := by
  cases interleave <;> cases bad <;> decide +kernel

theorem batch_grouped_ranks (bad : Bool) :
    preparedRanks (tripleBatch false bad) = some [0,1,1,0,1,1,0,1,1,0] := by
  cases bad <;> decide +kernel

theorem batch_interleaved_ranks (bad : Bool) :
    preparedRanks (tripleBatch true bad) = some [0,1,2,3,3,3,3,2,1,0] := by
  cases bad <;> decide +kernel

theorem batch_reordered (bad : Bool) (a : Nat → Bool) :
    (tripleBatch false bad).2.eval a = (tripleBatch true bad).2.eval a := by
  have perm : (tripleBatch false bad).2.Perm (tripleBatch true bad).2 := by cases bad <;> decide +kernel
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval_eq_true_iff,perm.mem_iff]

theorem batch_sat (interleave : Bool) : Satisfiable (tripleBatch interleave false) := by
  refine ⟨fun _ => false,?_,?_⟩
  · intro e he
    change e ∈ tripleRows false at he
    simp only [tripleRows,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · cases interleave <;> decide

theorem batch_unsat (interleave : Bool) : ¬ Satisfiable (tripleBatch interleave true) := by
  rintro ⟨a,affine,body⟩
  have unit (v : Nat) (seen : [(v,false)] ∈ (tripleBatch interleave true).2) : a v = false := by
    have hit := (CNF.eval_eq_true_iff ..).mp body [(v,false)] seen
    simpa [Clause.eval_cons,Literal.eval] using hit
  have x := unit 0 (by cases interleave <;> decide)
  have y := unit 1 (by cases interleave <;> decide)
  have z := unit 2 (by cases interleave <;> decide)
  have row : a 0 + (a 1 + (a 2 + 0)) = true := affine ⟨[0,1,2],true⟩ (by simp [tripleBatch,tripleRows])
  rw [x,y,z] at row
  exact Bool.false_ne_true (show false = true from row)

#print axioms hidden_third_minimum
#print axioms crossing_row_may_add_nothing
#print axioms batch_pair_empty
#print axioms batch_overlay_three
#print axioms batch_grouped_ranks
#print axioms batch_interleaved_ranks
#print axioms batch_reordered
#print axioms batch_sat
#print axioms batch_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.Overlay.Controls
