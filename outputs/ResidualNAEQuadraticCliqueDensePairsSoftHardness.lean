import ResidualNAEQuadraticCliqueDensePairsSoftClosure
import ResidualNAEQuadraticCliqueDensePairsSoftNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 5900000
attribute [local irreducible] ComputableInPolyTime

private abbrev E := encEnergy
private abbrev Q := Residual.encQuery
private abbrev B := encBool

private def hardNo : Energy := (-3,[((0,1),1),((0,2),1),((1,2),1)])

private theorem hard_no : ¬ Feasible hardNo := by
  have h : Iteration.terminal hardNo = some false := by decide +kernel
  exact fun yes => Bool.false_ne_true ((Iteration.terminal_exact h).mpr yes)

private theorem hard_above : AboveFloor hardNo := by
  unfold AboveFloor
  decide +kernel

def supportedInput (e : Energy) : Energy :=
  let c := Budget.normalize e
  if c.1 < Budget.floor c.2 then hardNo else e

theorem supported_input (e : Energy) : AboveFloor (supportedInput e) ∧
    (Feasible (supportedInput e) ↔ Feasible e) := by
  let c := Budget.normalize e
  change AboveFloor (if c.1 < Budget.floor c.2 then hardNo else e) ∧
    (Feasible (if c.1 < Budget.floor c.2 then hardNo else e) ↔ Feasible e)
  by_cases h : c.1 < Budget.floor c.2
  · rw [ite_eq_left h]
    exact ⟨hard_above,iff_of_false hard_no (fun fit => Budget.floor_rejects h ((Budget.normalize_feasible e).mpr fit))⟩
  · rw [ite_eq_right h]
    have clean : Fixed.Canonical c.2 := Fixed.normalize_canonical e
    have lo := le_of_not_gt h
    rw [floor_is_mass (fun r hr => (clean.2 r hr).1)] at lo
    exact ⟨lo,Iff.rfl⟩

theorem supported_poly : ComputableInPolyTime supportedInput E E := by
  let rows := encList encCoupling
  let c := Recover.normalize_poly
  let t := (fst encIntBin rows).comp c
  let lo := Budget.floor_poly.comp ((snd encIntBin rows).comp c)
  exact (intBin_lt' t lo).ite_decide (const hardNo) (id' (encIn := E))

def paidUndecided (q : Residual.Query) : Bool := (PaidCore.run q.2).isNone

def UndecidedFeasible : Set Residual.Query := {q | paidUndecided q = true ∧ Feasible q.2}

theorem paid_undecided_poly : ComputableInPolyTime paidUndecided Q B := by
  have run : ComputableInPolyTime PaidCore.run E (encOption B) :=
    Alternating.finish_poly.comp PaidCore.close_poly
  have h := bool_not.comp (run.comp (snd encUnary E)).optionIsSome
  have eq {α : Type} (o : Option α) : (!o.isSome) = o.isNone := by cases o <;> rfl
  exact h.of_enc_eq (fun q => congrArg encBool (eq (PaidCore.run q.2)).symm)

theorem paid_undecided_reduction : PolyTimeReducible encCNF Q NAEEUThreeSAT UndecidedFeasible := by
  let prep := (fst encUnary E).prod ((pad_poly.comp supported_poly).comp (snd encUnary E))
  refine ⟨fun f => ((Residual.source f).1,pad (supportedInput (Residual.source f).2)),prep.comp Residual.source_poly,?_⟩
  intro f
  obtain ⟨scope,correct⟩ := supported_input (Residual.source f).2
  change f ∈ NAEEUThreeSAT ↔ (PaidCore.run (pad (supportedInput (Residual.source f).2))).isNone = true ∧
    Feasible (pad (supportedInput (Residual.source f).2))
  rw [paid_run_undecided _ scope,pad_exact,correct,Residual.source_exact]
  simp

theorem paid_undecided_npComplete : NPComplete Q UndecidedFeasible := by
  have guard : UndecidedFeasible ∈ NP Q :=
    mem_NP_of_guard paid_undecided_poly Residual.feasible_mem_NP (fun _ => Iff.rfl)
  exact ⟨guard,NAEEUThreeSAT_npHard.trans paid_undecided_reduction⟩

private def control (target : Int) : Energy := (target,[((1,2),3),((1,3),-2),((2,3),1)])

private def measurements (e : Energy) : Nat × Nat × Int × Nat :=
  let q := pad e
  ((liveNames q.2).length,q.2.length,q.1-Budget.floor q.2,(Budget.pins q).length)

#guard measurements (control (-6)) == (38,703,4784,0)
#guard measurements (control (-7)) == (38,703,4783,0)

#print axioms paid_undecided_reduction
#print axioms paid_undecided_npComplete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
