import ResidualChoiceAffinePairSaturationNative

namespace CanonicalResidual.ProjectionWidth.AffinePairSaturation.Examples

open Cslib.Logic.PL Cslib.Complexity

def input (side : Bool) : CNF Nat :=
  [[(3,true),(5,false),(7,true)],[(1,true),(5,false),(7,false)],
   [(1,false),(5,false),(7,false)],[(2,side),(3,false),(7,true)]]

def first (side : Bool) : CNF Nat := input side ++ [[(3,true),(5,false)],[(5,false),(7,false)]]

def late (side : Bool) : Clause Nat := [(2,side),(5,false)]

def second (side : Bool) : CNF Nat := first side ++ [late side]

set_option maxRecDepth 15000 in
theorem first_scan (side : Bool) : advance (input side) = first side := by
  cases side <;> decide +kernel

set_option maxRecDepth 15000 in
theorem second_scan (side : Bool) : advance (first side) = second side := by
  cases side <;> decide +kernel

set_option maxRecDepth 15000 in
theorem second_fixed (side : Bool) : advance (second side) = second side := by
  cases side <;> decide +kernel

theorem late_is_new (side : Bool) : late side ∉ first side ∧ late side ∈ second side := by
  cases side <;> decide +kernel

theorem unchanged_name_count (side : Bool) :
    (input side).numVars = (first side).numVars ∧ (first side).numVars = (second side).numVars := by
  cases side <;> decide +kernel

theorem old_pass_misses (side : Bool) : late side ∉ AffinePairClosure.learned (input side) := by
  cases side <;> decide +kernel

def testLate (side : Bool) (f : CNF Nat) : Bool :=
  AffinePhaseClosure.failed (AffinePhaseClosure.cofactor f (2,!side)) (5,true)

theorem reused_after_pinning (side : Bool) :
    testLate side (input side) = false ∧ testLate side (first side) = true := by
  cases side <;> decide +kernel

private def witness (side : Bool) (v : Nat) : Bool :=
  if v = 2 then side else v == 3 || v == 5

theorem both_signs_have_models (side : Bool) :
    (input side).eval (witness side) = true ∧ (late (!side)).eval (witness side) = false := by
  cases side <;> decide +kernel

set_option maxHeartbeats 2400000 in
theorem two_round_result (side : Bool) : close (input side) = second side := by
  have unique : (input side).dedup = input side := by cases side <;> decide +kernel
  have two : (advance^[2] (input side)) = second side :=
    (Function.iterate_add_apply advance 1 1 (input side)).trans
      (by simp only [Function.iterate_one,first_scan,second_scan])
  have positive : 1 ≤ SemanticSupport.SignedSaturation.rowBudget (input side) := by
    unfold SemanticSupport.SignedSaturation.rowBudget
    omega
  have enough : 2 ≤ SemanticSupport.SignedLearning.fuel (input side) := by
    have mul := Nat.mul_le_mul (Nat.succ_le_succ positive)
      (Nat.succ_le_succ (Nat.zero_le (input side).numVars))
    simpa only [SemanticSupport.SignedLearning.fuel,Nat.mul_one] using mul
  rw [close_iterate,unique]
  generalize SemanticSupport.SignedLearning.fuel (input side) = fuel at enough ⊢
  calc
    (advance^[fuel] (input side)) =
        (advance^[fuel - 2 + 2] (input side)) :=
      congrArg (fun n => advance^[n] (input side)) (Nat.sub_add_cancel enough).symm
    _ = (advance^[fuel - 2] (advance^[2] (input side))) :=
      Function.iterate_add_apply advance _ _ _
    _ = second side := (congrArg (fun f => advance^[fuel - 2] f) two).trans
      (Function.iterate_fixed (second_fixed side) _)

theorem late_retained (side : Bool) : late side ∈ close (input side) := by
  rw [two_round_result]
  exact (late_is_new side).2

end CanonicalResidual.ProjectionWidth.AffinePairSaturation.Examples
