import ResidualImplicationSyndromeScaffoldPeriodBarrier

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope

set_option maxHeartbeats 2500000
set_option maxRecDepth 15500

def positive (x y z : Nat) : Clause Nat := [(x,true),(y,true),(z,true)]

def single : CNF Nat := [positive 0 1 2]

def cycle : CNF Nat :=
  [positive 0 1 2,positive 0 1 3,positive 0 1 4,positive 2 3 4]

private def one (a b c : Bool) : Bool := [a,b,c].countP id == 1

private theorem no_pattern :
    ∀ a b c d e : Bool, one a b c = true ∧ one a b d = true ∧
      one a b e = true ∧ one c d e = true → False := by decide +kernel

private theorem reads_one (a : Nat → Bool) (x y z : Nat) :
    (positive x y z).evalOne a = one (a x) (a y) (a z) := by
  cases hx : a x <;> cases hy : a y <;> cases hz : a z <;>
    simp [positive,one,Clause.evalOne,Literal.eval,hx,hy,hz]

theorem cycle_source_unsat : ¬ cycle.OneSatisfiable := by
  rintro ⟨a,covered⟩
  have each := (CNF.evalOne_eq_true_iff a cycle).mp covered
  apply no_pattern (a 0) (a 1) (a 2) (a 3) (a 4)
  refine ⟨?_,?_,?_,?_⟩
  · rw [← reads_one a 0 1 2]; exact each _ (by simp [cycle])
  · rw [← reads_one a 0 1 3]; exact each _ (by simp [cycle])
  · rw [← reads_one a 0 1 4]; exact each _ (by simp [cycle])
  · rw [← reads_one a 2 3 4]; exact each _ (by simp [cycle])

theorem cycle_raw_unsat : ¬ (raw cycle).Satisfiable := by
  rintro ⟨a,model⟩
  apply cycle_source_unsat
  refine ⟨a,(render_model ?_ ?_ a).mp model⟩
  · intro r hr
    simp [cycle] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  · intro r hr l hl
    simp [cycle] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [positive] at hl
    all_goals rcases hl with rfl | rfl | rfl <;> rfl

theorem cycle_raw_fixed : Fixed (Grounded.prepareCNF (raw cycle)) := by
  apply raw_fixed
  intro t ht
  simp [cycle,triple,positive] at ht
  rcases ht with rfl | rfl | rfl | rfl <;> decide

def verify : IO Unit := do
  let fixed := Grounded.prepareCNF (raw single)
  let released := (fixed.1,[edge 0 1])
  let sizes := (fixed.1.length,(reduce fixed).1.length,(reduce released).1.length)
  let closed := attempt 0 fixed
  let openSide := attempt 0 released
  let lifted := attempt 1 fixed
  if sizes != (1,1,0) || closed.isSome || openSide != some true || lifted != some true then
    throw (IO.userError s!"Controlled pair: {repr (sizes,closed,openSide,lifted)}")
  IO.println s!"Controlled pair: {repr (sizes,closed,openSide,lifted)}"
  let contradictory := Grounded.prepareCNF (raw cycle)
  let residual := reduce contradictory
  let shape := (contradictory.1.length,residual.1.length,contradictory.2.length)
  let separate := (XORSAT.solve contradictory.1,!(GuardImplicationTable.build contradictory.2).1)
  let joint := Joint.attempt residual
  if shape.1 != 4 || shape.2.1 == 0 || shape.2.2 != 12 || separate != (true,true) || joint.isSome then
    throw (IO.userError s!"Fixed UNSAT: {repr (shape,separate,joint)}")
  IO.println s!"Fixed UNSAT: {repr (shape,separate,joint)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier.Replay
