import ResidualPrivatePivotBinaryInterfaceNative
import ResidualCheckedBinaryInterfaceControls

namespace CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface.Controls

open Cslib.Logic.PL Cslib.Complexity
open BinaryComponentInterface (highNames high_names_mem)
open GuardComponents (Query)

set_option maxHeartbeats 7800000
set_option maxRecDepth 23000

def pins := [0,1,2]

def spokes : CNF Nat :=
  pins.flatMap fun v => [[(v,true),(10+v,false)],[(v,false),(10+v,true)]]

def interiorLinks : CNF Nat := [[(10,false),(11,true)],[(11,false),(12,true)]]

def outsideLinks : CNF Nat := [[(0,true),(1,false)],[(1,true),(2,false)],[(2,true),(0,false)]]

def tableSide : CNF Nat :=
  CheckedBinaryInterface.Controls.duplicateOn 20 CheckedBinaryInterface.Controls.equalThree

def positive : CNF Nat :=
  BinaryComponentInterface.Controls.addWitnesses 31 spokes ++ interiorLinks ++ outsideLinks ++ tableSide

def negative : CNF Nat := [[(0,false)],[(1,true)]] ++ positive

theorem discovers_cut :
    highNames positive 9 = pins ∧ highNames negative 9 = pins := by decide +kernel

theorem old_charge_above_budget :
    4096 ≤ CheckedBinaryInterface.work (TwoNameComponentQuotient.blocks (positive,pins)) ∧
      CheckedBinaryInterface.prepare 16 (positive,pins) = none := by decide +kernel

theorem new_charge_and_admission :
    billed (blocks (saturate (positive,pins),pins)) = 16 ∧
    billed (blocks (saturate (negative,pins),pins)) = 16 ∧
    (prepare 16 (positive,pins)).isSome = true ∧
    (prepare 16 (negative,pins)).isSome = true := by decide +kernel

theorem rejects_parity_on_cut :
    prepare 16 (CheckedBinaryInterface.Controls.evenThree,pins) = none := by decide +kernel

private theorem positive_sat : positive.Satisfiable :=
  ⟨fun _ => false,by decide +kernel⟩

private theorem negative_unsat : ¬ negative.Satisfiable := by
  rintro ⟨a,model⟩
  have each := (CNF.eval_eq_true_iff ..).mp model
  have unit0 := each [(0,false)] (by simp [negative])
  have unit1 := each [(1,true)] (by simp [negative])
  have zero : a 0 = false := by simpa [Clause.eval,Literal.eval] using unit0
  have one : a 1 = true := by simpa [Clause.eval,Literal.eval] using unit1
  have edge := each [(0,true),(1,false)] (by simp [negative,positive,outsideLinks])
  simp [Clause.eval,Literal.eval,zero,one] at edge

private theorem admits {f : CNF Nat} (length : 9 ≤ f.length) (cut : highNames f 9 = pins)
    (ready : (prepare 16 (f,pins)).isSome = true) : (solveWith 16 f).isSome = true := by
  have seen := high_names_mem f (level := 9) length
  rw [cut] at seen
  cases h : prepare 16 (f,pins) with
  | none => simp [h] at ready
  | some g => simp [solve_with_admits seen h]

theorem decides_mixed_positive : solveWith 16 positive = some true := by
  have ready := admits (f := positive) (by decide +kernel) discovers_cut.1 new_charge_and_admission.2.2.1
  cases got : solveWith 16 positive with
  | none => simp [got] at ready
  | some a => exact congrArg some ((solve_with_exact got).mpr positive_sat)

theorem decides_mixed_negative : solveWith 16 negative = some false := by
  have ready := admits (f := negative) (by decide +kernel) discovers_cut.2 new_charge_and_admission.2.2.2
  cases got : solveWith 16 negative with
  | none => simp [got] at ready
  | some a => exact congrArg some (Bool.eq_false_of_not_eq_true
      (fun yes => negative_unsat ((solve_with_exact got).mp yes)))

end CanonicalResidual.PinSummary.ExteriorScope.PrivatePivotBinaryInterface.Controls
