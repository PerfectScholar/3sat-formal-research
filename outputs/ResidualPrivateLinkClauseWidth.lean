
import ResidualPrivateLinkWidthBarrier

namespace CanonicalResidual.PrivateLinkComponents.WidthBarrier

open Cslib.Logic.PL
open DistinctSupports (support support_mem)
open PropagationRepair (opposite)
open SignedPropagationSubstitution (tautology)

private def deny (r : Clause Nat) (v : Nat) : Bool := !(r.contains (v,true))

private theorem deny_false {r : Clause Nat} (plain : tautology r = false) : r.eval (deny r) = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨⟨v,b⟩,hr,hit⟩ := (Clause.eval_eq_true_iff ..).mp yes
  cases b
  · have forbidden : (v,true) ∈ r := by
      apply List.contains_iff_mem.mp
      simpa [deny] using hit
    have active : tautology r = true := List.any_eq_true.mpr
      ⟨(v,false),hr,List.contains_iff_mem.mpr forbidden⟩
    exact Bool.false_ne_true (plain.symm.trans active)
  · simp [deny] at hit
    exact hit hr

theorem exists_denial {r : Clause Nat} (plain : tautology r = false) :
    ∃ a : Nat → Bool, r.eval a = false :=
  ⟨deny r,deny_false plain⟩

/-- A pointwise CNF presentation of a non-tautological disjunction has a clause
containing every variable of the disjunction. Extra unquantified variables are allowed. -/
theorem representation_contains {r : Clause Nat} {f : CNF Nat}
    (plain : tautology r = false) (same : ∀ a : Nat → Bool, f.eval a = true ↔ r.eval a = true) :
    ∃ c ∈ f, support r ⊆ support c := by
  classical
  have denied : f.eval (deny r) = false :=
    Bool.eq_false_iff.mpr (fun yes => Bool.false_ne_true ((deny_false plain).symm.trans ((same _).mp yes)))
  have witness : ∃ c ∈ f, c.eval (deny r) = false := by
    by_contra! misses
    have yes : f.eval (deny r) = true := (CNF.eval_eq_true_iff ..).mpr
      (fun c used => Bool.eq_true_of_ne_false (misses c used))
    exact Bool.false_ne_true (denied.symm.trans yes)
  obtain ⟨c,hc,bad⟩ := witness
  refine ⟨c,hc,?_⟩
  intro v hv
  obtain ⟨l,seen,rfl⟩ := support_mem.mp hv
  let a := Function.update (deny r) l.1 l.2
  have model : r.eval a = true := (Clause.eval_eq_true_iff ..).mpr ⟨l,seen,Function.update_self ..⟩
  have cGood := (CNF.eval_eq_true_iff ..).mp ((same a).mpr model) c hc
  obtain ⟨k,hk,value⟩ := (Clause.eval_eq_true_iff ..).mp cGood
  have together : k.1 = l.1 := by
    by_contra separate
    have pre : deny r k.1 = k.2 := by simpa [a,Function.update_of_ne separate] using value
    have impossible := (Clause.eval_eq_true_iff ..).mpr ⟨k,hk,pre⟩
    exact Bool.false_ne_true (bad.symm.trans impossible)
  exact support_mem.mpr ⟨k,hk,together⟩

theorem non_taut_width_lower {r : Clause Nat} {f : CNF Nat}
    (plain : tautology r = false) (same : ∀ a : Nat → Bool, f.eval a = true ↔ r.eval a = true) :
    ∃ c ∈ f, (support r).card ≤ c.length := by
  obtain ⟨c,hc,sub⟩ := representation_contains plain same
  refine ⟨c,hc,(Finset.card_le_card sub).trans ?_⟩
  change (c.map Prod.fst).toFinset.card ≤ c.length
  exact (List.toFinset_card_le _).trans_eq (List.length_map ..)

#print axioms non_taut_width_lower

end CanonicalResidual.PrivateLinkComponents.WidthBarrier
