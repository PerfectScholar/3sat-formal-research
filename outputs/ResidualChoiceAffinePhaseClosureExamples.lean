import ResidualChoiceAffinePhaseClosureNative
import ResidualChoiceBundleCompiledParityInput

namespace CanonicalResidual.ProjectionWidth.AffinePhaseClosure.Examples

open Cslib.Logic.PL
open CanonicalResidual.ChoiceCapacity.Transversal.Deficit.BundleSelection.PairClosure.CompiledParity (source)

def rest : CNF Nat := source.tail

def guarded (side : Bool) (aux : Nat) : CNF Nat :=
  [[(0,side),(1,true),(aux,true)],[(aux,false),(2,true),(3,true)]]

def maskedWith (f : CNF Nat) : CNF Nat := guarded true 7 ++ guarded false 8 ++ f

def masked : CNF Nat := maskedWith rest

def cascade : CNF Nat :=
  [[(0,false),(9,true),(8,true)],[(8,false),(1,true),(10,true)],[(10,false),(2,true),(3,true)]] ++
    guarded true 7 ++ rest

private def witness (v : Nat) : Bool := v == 0 || v == 9


def lost : Clause Nat := [(1,true),(2,true),(3,true)]

private def lift (a : Nat → Bool) (v : Nat) : Bool :=
  if v = 7 then !a 1 else if v = 0 ∨ v = 8 then false else a v

private theorem forceRow {side : Bool} {aux : Nat} {a : Nat → Bool}
    (active : a 0 ≠ side) (live : (guarded side aux).eval a = true) :
    lost.eval a = true := by
  cases av : a aux <;> cases bv : a 1 <;> cases cv : a 2 <;> cases dv : a 3 <;>
    simp_all [guarded,lost,CNF.eval_cons,Clause.eval_cons,Literal.eval]

theorem mask_exact (f : CNF Nat) (outside : ∀ v ∈ f.vars, v ∉ [0,7,8]) (a : Nat → Bool) :
    CNF.eval a (lost :: f) = true ↔
      ∃ b : Nat → Bool, (∀ v, v ∉ [0,7,8] → b v = a v) ∧ (maskedWith f).eval b = true := by
  have retains (b : Nat → Bool) (same : ∀ v, v ∉ [0,7,8] → b v = a v) : f.eval b = f.eval a :=
    CNF.eval_congr (fun v hv => same v (outside v hv))
  constructor
  · intro model
    have both : lost.eval a = true ∧ f.eval a = true :=
      (Bool.and_eq_true _ _).mp (show (lost.eval a && f.eval a) = true from model)
    have same (v : Nat) (clear : v ∉ [0,7,8]) : lift a v = a v := by
      simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at clear
      simp [lift,clear.1,clear.2.1,clear.2.2]
    refine ⟨lift a,same,?_⟩
    have firstPair : (guarded true 7).eval (lift a) = true := by
      cases x : a 1 <;> cases y : a 2 <;> cases z : a 3 <;>
        simp_all [guarded,lift,lost,CNF.eval_cons,Clause.eval_cons,Literal.eval]
    have idle : (guarded false 8).eval (lift a) = true := by
      simp [guarded,lift,CNF.eval_cons,Clause.eval_cons,Literal.eval]
    simp [maskedWith,CNF.eval_append,firstPair,idle,retains _ same,both.2]
  · rintro ⟨b,same,model⟩
    have parts : ((guarded true 7).eval b = true ∧ (guarded false 8).eval b = true) ∧
        f.eval b = true := by
      simpa only [maskedWith,CNF.eval_append,Bool.and_eq_true] using model
    have needs : lost.eval b = true := by
      cases bit : b 0
      · exact forceRow (by simp [bit]) parts.1.1
      · exact forceRow (by simp [bit]) parts.1.2
    have oldRow : lost.eval b = lost.eval a := by
      simp only [lost,Clause.eval_cons,Clause.eval_nil,Literal.eval,
        same 1 (by decide),same 2 (by decide),same 3 (by decide)]
    exact (Bool.and_eq_true _ _).mpr
      ⟨oldRow.symm.trans needs,(retains b same).symm.trans parts.2⟩

theorem masked_exact : masked.Satisfiable ↔ source.Satisfiable := by
  have outside : ∀ v ∈ rest.vars, v ∉ [0,7,8] := by
    have listed : rest.vars.all (fun v => !([0,7,8] : List Nat).contains v) = true := by
      decide +kernel
    intro v hv forbidden
    have clear := List.all_eq_true.mp listed v hv
    simp [forbidden] at clear
  change (maskedWith rest).Satisfiable ↔ CNF.Satisfiable (lost :: rest)
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,(mask_exact rest outside b).mpr ⟨b,fun _ _ => rfl,hb⟩⟩
  · rintro ⟨a,ha⟩
    obtain ⟨b,_,hb⟩ := (mask_exact rest outside a).mp ha
    exact ⟨b,hb⟩

theorem both_masked_width_three :
    (∀ r ∈ masked, r.length = 3) ∧ (∀ r ∈ cascade, r.length = 3) := by
  have a : masked.all (fun r => r.length == 3) = true := by decide +kernel
  have b : cascade.all (fun r => r.length == 3) = true := by decide +kernel
  exact ⟨fun _ h => beq_iff_eq.mp (List.all_eq_true.mp a _ h),
    fun _ h => beq_iff_eq.mp (List.all_eq_true.mp b _ h)⟩

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem masked_root_misses : refutes masked = false := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
theorem masked_both_phases :
    failed masked (0,false) = true ∧ failed masked (0,true) = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 30000000 in
theorem masked_rejected : reject masked = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 24000000 in
theorem cascade_delayed :
    failed cascade (9,false) = false ∧ findFailed cascade = some (0,false) ∧
      findFailed (step cascade) = some (9,false) ∧
      (step (step cascade)).distinctVars.length + 2 = cascade.distinctVars.length := by
  decide +kernel

theorem masked_before_cover : rejectBeforeCover masked = true := by
  simp [rejectBeforeCover,masked_rejected]

theorem cascade_satisfiable : cascade.Satisfiable :=
  ⟨witness,by decide +kernel⟩

theorem cascade_retained : reject cascade = false :=
  Bool.eq_false_iff.mpr fun rejects => reject_sound rejects cascade_satisfiable

end CanonicalResidual.ProjectionWidth.AffinePhaseClosure.Examples
