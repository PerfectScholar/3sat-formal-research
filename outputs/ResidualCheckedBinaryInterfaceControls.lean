import ResidualCheckedBinaryInterfaceNative
import ResidualBinaryComponentInterfaceControls

namespace CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface.Controls

open Cslib.Logic.PL
open GuardComponents (Block splitRows)
open TwoNameComponentQuotient (Names blocks)
open BinaryComponentInterface (inside highNames)

set_option maxHeartbeats 7400000
set_option maxRecDepth 25000

def pins : Names := [0,1,2]

def duplicateOn (name : Nat) (f : CNF Nat) : CNF Nat :=
  f.flatMap fun r => [r ++ [(name,true)],r ++ [(name,false)]]

def equalThree : CNF Nat :=
  [[(0,true),(1,false)],[(0,false),(1,true)],[(1,true),(2,false)],[(1,false),(2,true)]]

def evenThree : CNF Nat :=
  [[(0,true),(1,true),(20,false)],[(0,true),(1,false),(20,true)],
    [(0,false),(1,true),(20,true)],[(0,false),(1,false),(20,false)],
    [(2,true),(20,false)],[(2,false),(20,true)]]

def equalBlock : Block := splitRows (duplicateOn 20 equalThree,pins)
def parityBlock : Block := splitRows (evenThree,pins)

theorem three_pin_equal_block :
    inside equalBlock = pins ∧ cost equalBlock = 16 ∧ (checked 16 equalBlock).isSome = true := by
  decide +kernel

theorem three_pin_parity_block :
    inside parityBlock = pins ∧ cost parityBlock = 16 ∧ checked 16 parityBlock = none := by
  decide +kernel

theorem parity_is_not_majority_closed : ¬ Closed parityBlock := by
  intro closed
  have admits := checked_closed.mpr ⟨Nat.le_of_eq three_pin_parity_block.2.1,closed⟩
  rw [three_pin_parity_block.2.2] at admits
  contradiction

def edges := BinaryComponentInterface.Controls.edges 4

def positive : CNF Nat :=
  BinaryComponentInterface.Controls.addWitnesses 4 edges ++
  BinaryComponentInterface.Controls.addWitnesses 10 edges ++ duplicateOn 20 equalThree

def negative : CNF Nat := [[(0,false)],[(1,true)]] ++ positive

theorem threshold_finds_four : highNames positive 9 = [0,1,2,3] ∧
    highNames negative 9 = [0,1,2,3] := by decide +kernel

theorem accepted_cuts :
    work (blocks (positive,highNames positive 9)) = 64 ∧
    work (blocks (negative,highNames negative 9)) = 68 ∧
    (prepare 68 (positive,highNames positive 9)).isSome = true ∧
    (prepare 68 (negative,highNames negative 9)).isSome = true := by decide +kernel

theorem arity_guard_declines :
    BinaryComponentInterface.admit 68 (negative,highNames negative 9) = none := by decide +kernel

private theorem positive_sat : positive.Satisfiable :=
  ⟨fun _ => false,by decide +kernel⟩

private theorem negative_unsat : ¬ negative.Satisfiable := by
  rintro ⟨a,model⟩
  have each := (CNF.eval_eq_true_iff ..).mp model
  have unit0 := each [(0,false)] (by simp [negative])
  have unit1 := each [(1,true)] (by simp [negative])
  have zero : a 0 = false := by simpa [Clause.eval,Literal.eval] using unit0
  have one : a 1 = true := by simpa [Clause.eval,Literal.eval] using unit1
  have wrapped : (BinaryComponentInterface.Controls.addWitnesses 4 edges).eval a = true := by
    apply (CNF.eval_eq_true_iff ..).mpr
    exact fun c hc => each c (by simp [negative,positive,hc])
  rw [BinaryComponentInterface.Controls.add_witnesses_eval] at wrapped
  have edge := (CNF.eval_eq_true_iff ..).mp wrapped [(0,true),(1,false)] (by decide +kernel)
  simp [Clause.eval,Literal.eval,zero,one] at edge

theorem decides_three_pin_model : solveWith 68 positive = some true := by
  have seen := BinaryComponentInterface.high_names_mem positive (level := 9) (by decide +kernel)
  have ready := solve_with_admits_prepared seen accepted_cuts.2.2.1
  cases got : solveWith 68 positive with
  | none => simp [got] at ready
  | some a => exact congrArg some ((solve_with_exact got).mpr positive_sat)

theorem decides_three_pin_refutation : solveWith 68 negative = some false := by
  have seen := BinaryComponentInterface.high_names_mem negative (level := 9) (by decide +kernel)
  have ready := solve_with_admits_prepared seen accepted_cuts.2.2.2
  cases got : solveWith 68 negative with
  | none => simp [got] at ready
  | some a => exact congrArg some (Bool.eq_false_of_not_eq_true
      (fun yes => negative_unsat ((solve_with_exact got).mp yes)))

end CanonicalResidual.PinSummary.ExteriorScope.CheckedBinaryInterface.Controls
