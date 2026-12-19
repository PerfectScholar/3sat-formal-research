import ResidualTwoPinChoiceGuardedContractionBank

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance (Assignment)

set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

private theorem falsify (r : Clause Nat) (distinct : (r.map Prod.fst).Nodup) :
    ∃ a : Assignment, r.eval a ≠ true := by
  classical
  let name (l : {l // l ∈ r}) := l.1.1
  have injective : Function.Injective name := by
    intro p q same
    exact Subtype.ext (List.inj_on_of_nodup_map distinct p.2 q.2 same)
  let wrong (l : {l // l ∈ r}) := !l.1.2
  let a := Function.extend name wrong (fun _ => false)
  refine ⟨a,fun yes => ?_⟩
  obtain ⟨l,used,good⟩ := (Clause.eval_eq_true_iff ..).mp yes
  have bit : a l.1 = !l.2 := injective.extend_apply wrong _ ⟨l,used⟩
  have wrongBit := bit.symm.trans good
  cases bound : l.2 <;> simp [bound] at wrongBit

theorem distinct_clause_minimum_width {r : Clause Nat} (distinct : (r.map Prod.fst).Nodup)
    {f : CNF Nat} (equiv : ∀ a : Assignment,f.eval a = true ↔ r.eval a = true) :
    ∃ c ∈ f,r.length ≤ c.length := by
  classical
  obtain ⟨a,miss⟩ := falsify r distinct
  obtain ⟨c,used,denied⟩ : ∃ c ∈ f,c.eval a ≠ true := by
    by_contra! all
    exact miss ((equiv a).mp ((CNF.eval_eq_true_iff ..).mpr all))
  have every : r.map Prod.fst ⊆ c.map Prod.fst := by
    intro n present
    obtain ⟨l,inClause,rfl⟩ := List.mem_map.mp present
    by_contra away
    let b := Function.update a l.1 l.2
    have yes : r.eval b = true := (Clause.eval_eq_true_iff ..).mpr
      ⟨l,inClause,Function.update_self ..⟩
    have same : c.eval b = c.eval a := by
      apply Clause.eval_congr
      intro k belongs
      exact Function.update_of_ne
        (fun hits => away (List.mem_map.mpr ⟨k,belongs,hits⟩)) _ _
    exact denied (same ▸ (CNF.eval_eq_true_iff ..).mp ((equiv b).mpr yes) _ used)
  exact ⟨c,used,by simpa only [List.length_map] using distinct.length_le_of_subset every⟩

theorem unpinned_minimum_five (g : Gated) (distinct : ((visibleRow g).map Prod.fst).Nodup)
    {f : CNF Nat} (equiv : ∀ a : Assignment,f.eval a = true ↔
      (emit g none none).eval a = true) : ∃ c ∈ f,5 ≤ c.length := by
  have atom (a : Assignment) : (emit g none none).eval a = true ↔ (visibleRow g).eval a = true := by
    change CNF.eval a ([visibleRow g] : CNF Nat) = true ↔ _
    simp only [CNF.eval_cons,CNF.eval_nil,Bool.and_true]
  have big : ∃ c ∈ f,(visibleRow g).length ≤ c.length :=
    distinct_clause_minimum_width distinct (fun a => (equiv a).trans (atom a))
  simpa only [show (visibleRow g).length = 5 from rfl] using big

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
