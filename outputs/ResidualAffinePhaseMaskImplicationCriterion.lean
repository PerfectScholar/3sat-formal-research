import ResidualAffinePhaseMaskImplicationAbsorption

/-! A missed two-literal row supplies a ternary-XOR counterexample to affinity. -/
namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn Equations)
open Cofactor (Assignment)
open CanonicalResidual.PinSummary.ExteriorScope
open SharedXORFactors

private theorem counter_implication {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {l r : Literal Nat} (miss : ¬ GuardImplicationTable.precedes (GuardImplicationTable.build f) l r = true) :
    ∃ a : Assignment, f.eval a = true ∧ l.eval a = true ∧ r.eval a = false := by
  by_contra unavailable
  apply miss
  apply (GuardImplicationTable.precedes_exact width _ _).mpr
  intro a model on
  cases hr : r.eval a
  · exact (unavailable ⟨a,model,on,hr⟩).elim
  · rfl

private theorem mix_eval (l : Literal Nat) (a b c : Assignment) :
    l.eval (fun v => a v + b v + c v) = l.eval a + l.eval b + l.eval c := by
  obtain ⟨v,s⟩ := l
  cases s <;> cases ha : a v <;> cases hb : b v <;> cases hc : c v <;>
    simp [Literal.eval,ha,hb,hc,Bool.add_eq_xor]

theorem missed_binary_witness {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    {l r : Literal Nat} (used : [l,r] ∈ f)
    (miss : mark (GuardImplicationTable.build f) [l,r] = none) :
    ∃ a b c : Assignment, f.eval a = true ∧ f.eval b = true ∧ f.eval c = true ∧
      f.eval (fun v => a v + b v + c v) = false := by
  let o := GuardImplicationTable.build f
  change markTwo o l r = none at miss
  have nL : ¬ GuardImplicationTable.precedes o l.negate l = true := by
    intro hit
    simp [markTwo,hit] at miss
  have nR : ¬ GuardImplicationTable.precedes o r.negate r = true := by
    intro hit
    simp [markTwo,nL,hit] at miss
  have both : ¬ GuardImplicationTable.precedes o r l.negate = true := by
    intro hit
    simp [markTwo,nL,nR,hit] at miss
  obtain ⟨a,ha,_,al⟩ := counter_implication width nL
  obtain ⟨b,hb,_,br⟩ := counter_implication width nR
  obtain ⟨c,hc,cr,lc⟩ := counter_implication width both
  have ar : r.eval a = true := by
    simpa [Clause.eval_cons,al] using (CNF.eval_eq_true_iff ..).mp ha _ used
  have bl : l.eval b = true := by
    simpa [Clause.eval_cons,br] using (CNF.eval_eq_true_iff ..).mp hb _ used
  have cl : l.eval c = true := by simpa using lc
  refine ⟨a,b,c,ha,hb,hc,?_⟩
  cases result : f.eval (fun v => a v + b v + c v)
  · rfl
  · have yes := (CNF.eval_eq_true_iff ..).mp result _ used
    have lmiss : l.eval (fun v => a v + b v + c v) = false := by
      rw [mix_eval,al,bl,cl]
      rfl
    have rmiss : r.eval (fun v => a v + b v + c v) = false := by
      rw [mix_eval,ar,br,cr]
      rfl
    simp [Clause.eval_cons,lmiss,rmiss] at yes

theorem mark_width {o : Oracle} {r : Row} {e : Eqn} (hit : mark o r = some e) : e.vars.length ≤ 2 := by
  rcases r with _ | ⟨l,_ | ⟨r,_ | ⟨_,_⟩⟩⟩
  · cases hit
    exact Nat.zero_le _
  · cases hit
    exact Nat.le_succ 1
  · change markTwo o l r = some e at hit
    unfold markTwo at hit
    split at hit
    · cases hit
      exact Nat.le_succ 1
    · split at hit
      · cases hit
        exact Nat.le_succ 1
      · split at hit
        · cases hit
          exact le_rfl
        · cases hit
  · cases hit

theorem convert_narrow (p : Oracle × CNF Nat) : AffineWidthTwo.Narrow (convert p).1 := by
  intro e he
  obtain ⟨r,_,h⟩ := convert_equation.mp he
  exact mark_width h

def AffineModels (f : CNF Nat) : Prop := ∃ G : Equations, ∀ a : Assignment,
  G.Holds a ↔ f.eval a = true

theorem all_absorbed_of_affine {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2)
    (affine : AffineModels f) : (convert (GuardImplicationTable.build f,f)).2 = [] := by
  obtain ⟨G,exactly⟩ := affine
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro c next
  obtain ⟨used,miss⟩ := convert_clause.mp next
  have small := width c used
  rcases c with _ | ⟨l,_ | ⟨r,_ | ⟨_,_⟩⟩⟩
  · cases miss
  · cases miss
  · obtain ⟨a,b,d,ha,hb,hd,bad⟩ := missed_binary_witness width used miss
    have all := AffineWidthTwo.mix3 ((exactly a).mpr ha) ((exactly b).mpr hb) ((exactly d).mpr hd)
    have still := (exactly _).mp all
    rw [bad] at still
    cases still
  · simp at small

theorem affine_iff_absorbed {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) :
    AffineModels f ↔ (convert (GuardImplicationTable.build f,f)).2 = [] := by
  refine ⟨all_absorbed_of_affine width,fun empty => ?_⟩
  refine ⟨(convert (GuardImplicationTable.build f,f)).1,fun a => ?_⟩
  have model := convert_exact (base := f) (f := f) width a id
  simpa [AffineUnitPropagation.Holds,empty] using model

theorem affine_iff_narrow {f : CNF Nat} (width : ∀ r ∈ f, r.length ≤ 2) :
    AffineModels f ↔ ∃ G : Equations, AffineWidthTwo.Narrow G ∧ ∀ a : Assignment,
      G.Holds a ↔ f.eval a = true := by
  refine ⟨fun aff => ?_,fun ⟨G,_,law⟩ => ⟨G,law⟩⟩
  have empty := all_absorbed_of_affine width aff
  refine ⟨(convert (GuardImplicationTable.build f,f)).1,convert_narrow _,fun a => ?_⟩
  have model := convert_exact (base := f) (f := f) width a id
  simpa [AffineUnitPropagation.Holds,empty] using model

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.ImplicationAbsorption
