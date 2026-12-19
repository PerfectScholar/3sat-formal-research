import ModThreePairMasksHornDirect

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.Cofactor.HornBlock

set_option maxHeartbeats 1900000

def maskOf (chosen : Clause Nat) (i : Nat) : Bool := chosen.contains (i,true)

def paint (chosen : Clause Nat) (f : CNF Nat) : CNF Nat := PolarityChange.formula (maskOf chosen) f

def zeroCheck (f : CNF Nat) : Bool := f.all (fun c => c.any (fun l => !l.2))

def withMask (chosen : Clause Nat) (constraints : CNF Nat) (rows : System) : Option Bool :=
  if zeroCheck (paint chosen constraints) then
    (compile rows).map (fun f => HornSAT.solve (paint chosen f))
  else none

def fast (rows : System) : Option Bool :=
  let constraints := directChecks rows
  let chosen := TwoSAT.chosenLiterals constraints
  withMask chosen constraints rows

private theorem zeroCheck_exact (f : CNF Nat) : zeroCheck f = f.eval (fun _ => false) := by
  apply Bool.eq_iff_iff.mpr
  simp only [zeroCheck,List.all_eq_true,CNF.eval_eq_true_iff]
  refine forall₂_congr fun c hc => ?_
  rw [List.any_eq_true,Clause.eval_eq_true_iff]
  refine exists_congr fun l => ?_
  cases l.2 <;> simp

theorem paint_check (chosen : Clause Nat) (f : CNF Nat) :
    zeroCheck (paint chosen f) = f.eval (maskOf chosen) := by
  rw [zeroCheck_exact,paint,PolarityChange.formula_eval]
  congr 1
  funext i
  cases h : maskOf chosen i <;>
    simp [PolarityChange.assignment,SignedPropagationSubstitution.signedValue,h]

private theorem fast_checked (rows : System) :
    zeroCheck (paint (TwoSAT.chosenLiterals (directChecks rows)) (directChecks rows)) =
      TwoSAT.solve (directChecks rows) := by
  have small : (directChecks rows).all (fun c => Decidable.decide (c.length ≤ 2)) = true :=
    List.all_eq_true.mpr (fun c used => decide_eq_true (directChecks_width rows c used))
  rw [paint_check,TwoSAT.solve,small,Bool.true_and]
  rfl

theorem fast_agrees {n : Nat} {rows : System} (size : Width n rows) :
    fast rows = solveRows rows := by
  unfold fast withMask
  dsimp only
  rw [fast_checked]
  by_cases found : TwoSAT.solve (directChecks rows) = true
  · have mask : (directChecks rows).eval (maskOf (TwoSAT.chosenLiterals (directChecks rows))) = true := by
      rw [← paint_check,fast_checked]
      exact found
    have common := (directChecks_exact size _).mp mask
    have cap : rows.all bounded = true := List.all_eq_true.mpr fun r hr =>
      decide_eq_true (show (support r).length ≤ 4 by
        by_contra! wide
        exact wide_not_meet (size r hr) (by omega) _ (common r hr))
    have compiled : compile rows = some (rows.flatMap localCNF) := by simp [compile,cap]
    have oriented := (compile_common_iff size compiled _).mpr common
    have checked : (solveRows rows).isSome = true :=
      (solveRows_available size compiled).mpr ⟨_,common⟩
    obtain ⟨b,old⟩ := Option.isSome_iff_exists.mp checked
    have equivalent : HornSAT.solve (paint (TwoSAT.chosenLiterals (directChecks rows))
        (rows.flatMap localCNF)) = true ↔ Peel.Accepts n rows := by
      rw [paint,HornSAT.solve_eq_true_iff,and_iff_right oriented,PolarityChange.formula_sat]
      exact exists_congr (compile_exact size compiled)
    simp [found,compiled,old,Bool.eq_iff_iff.mpr (equivalent.trans (solveRows_exact size old).symm)]
  · have miss := Bool.eq_false_iff.mpr found
    simp [miss,direct_negative size miss]

theorem fast_exact {n : Nat} {rows : System} (size : Width n rows) {b : Bool}
    (hit : fast rows = some b) : b = true ↔ Peel.Accepts n rows := by
  rw [fast_agrees size] at hit
  exact solveRows_exact size hit

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold
