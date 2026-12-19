import ResidualGuardedLayerBankBranchPortVetoStarNative
import ResidualScopeGuardStarLinearBarrier

/-! One signed star cannot carry any nontrivial short consequence of a linear source. -/
namespace CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear

open Cslib.Logic.PL
open PinSummary.ExteriorScope.GuardMiddleCut
open StarConsequences.LinearBarrier (Taut)
open DistinctSupports (support support_mem)
open HornPair (LinearThree)

set_option maxHeartbeats 550000

def Separated (r s : Clause Nat) : Prop :=
  r = s ∨ ∀ l ∈ r, l ∈ s → ∀ t ∈ r, t.1 ∈ support s → t.1 = l.1

def Shape (f : CNF Nat) : Prop :=
  (∀ r ∈ f, r.length = 3 ∧ (support r).card = 3) ∧ ∀ r ∈ f, ∀ s ∈ f, Separated r s

theorem of_linear {f : CNF Nat} (shape : LinearThree f) : Shape f := by
  refine ⟨shape.1,?_⟩
  intro r hr s hs
  by_cases eq : r = s
  · exact Or.inl eq
  · refine Or.inr ?_
    intro l hl inS t ht other
    by_contra apart
    have incl : ({t.1,l.1} : Finset Nat) ⊆ support r ∩ support s := by
      intro v member
      rcases Finset.mem_insert.mp member with rfl | last
      · exact Finset.mem_inter.mpr ⟨support_mem.mpr ⟨t,ht,rfl⟩,other⟩
      · obtain rfl := Finset.mem_singleton.mp last
        exact Finset.mem_inter.mpr ⟨support_mem.mpr ⟨l,hl,rfl⟩,support_mem.mpr ⟨l,inS,rfl⟩⟩
    have large := Finset.card_le_card incl
    rw [Finset.card_pair apart] at large
    have small := shape.2 r hr s hs eq
    omega

theorem extends_pinned_star {f : CNF Nat} (shape : Shape f) (l : Literal Nat)
    (pins : Finset Nat) (few : pins.card ≤ 2) (guard : l.1 ∈ pins) (a : Nat → Bool) :
    ∃ b : Nat → Bool, (star f l).eval b = true ∧ ∀ w ∈ pins, b w = a w := by
  classical
  let Rows := {r : Clause Nat // r ∈ star f l}
  have free (r : Rows) : ∃ t ∈ r.val, t.1 ∉ pins := by
    have full := (shape.1 r.val (star_subset f l r.property)).2
    have notCovered : ¬ support r.val ⊆ pins := fun incl => by
      have tooMany := Finset.card_le_card incl
      omega
    obtain ⟨w,member,outside⟩ := Finset.not_subset.mp notCovered
    obtain ⟨t,used,eq⟩ := support_mem.mp member
    exact ⟨t,used,eq.symm ▸ outside⟩
  let chosen (r : Rows) := Classical.choose (free r)
  have chosen_mem (r : Rows) : chosen r ∈ r.val := (Classical.choose_spec (free r)).1
  have chosen_free (r : Rows) : (chosen r).1 ∉ pins := (Classical.choose_spec (free r)).2
  have unique : Function.Injective (fun r : Rows => (chosen r).1) := by
    intro r s same
    apply Subtype.ext
    rcases shape.2 r.val (star_subset f l r.property) s.val (star_subset f l s.property) with eq | shared
    · exact eq
    · have pinUsed (p : Rows) : l ∈ p.val := List.contains_iff_mem.mp (List.mem_filter.mp p.property).2
      have inS : (chosen r).1 ∈ support s.val := support_mem.mpr ⟨chosen s,chosen_mem s,same.symm⟩
      have eq := shared l (pinUsed r) (pinUsed s) (chosen r) (chosen_mem r) inS
      exact (chosen_free r (eq.symm ▸ guard)).elim
  let b (w : Nat) := if h : ∃ r : Rows,(chosen r).1 = w then (chosen (Classical.choose h)).2 else a w
  refine ⟨b,(CNF.eval_eq_true_iff ..).mpr ?_,?_⟩
  · intro r used
    let row : Rows := ⟨r,used⟩
    have hit : ∃ s : Rows,(chosen s).1 = (chosen row).1 := ⟨row,rfl⟩
    have eq := unique (Classical.choose_spec hit)
    exact (Clause.eval_eq_true_iff ..).mpr ⟨chosen row,chosen_mem row,by simp only [b,dite_eq_left hit,eq]⟩
  · intro w hw
    have absent : ¬ ∃ r : Rows,(chosen r).1 = w := fun ⟨r,eq⟩ => chosen_free r (eq.symm ▸ hw)
    simp only [b,dite_eq_right absent]

theorem anchored_taut {l : Literal Nat} {r : Clause Nat} (anchor : Anchored l r) :
    Taut r ↔ r = [l,l.negate] := by
  have off (a : Nat → Bool) (h : a l.1 = !l.2) : l.eval a = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    have same := (Literal.eval_eq_true_iff ..).mp on
    cases b : l.2 <;> simp_all
  rcases anchor with rfl | ⟨t,rfl⟩
  · constructor
    · intro all
      have h := all (fun _ => !l.2)
      have bad := off (fun _ => !l.2) rfl
      simp [Clause.eval_cons,Clause.eval_nil,bad] at h
    · intro wrong
      cases wrong
  · constructor
    · intro all
      let a (v : Nat) := if v = l.1 then !l.2 else !t.2
      have misses : l.eval a = false := off a (by simp [a])
      have target : a t.1 = t.2 := (Literal.eval_eq_true_iff ..).mp
        (by simpa [Clause.eval_cons,Clause.eval_nil,misses] using all a)
      have name : t.1 = l.1 := by
        by_contra apart
        rw [show a t.1 = !t.2 by simp [a,apart]] at target
        cases b : t.2 <;> simp_all
      have bit : t.2 = !l.2 := target.symm.trans (by simp [a,name])
      exact congrArg (fun w => [l,w]) (Prod.ext name bit)
    · intro same
      have eq : t = l.negate := (List.cons.inj (List.cons.inj same).2).1
      subst t
      intro a
      obtain ⟨v,b⟩ := l
      cases b <;> cases h : a v <;> simp [Clause.eval_cons,Clause.eval_nil,Literal.eval,Std.Sat.Literal.negate,h]

theorem base_empty {f : CNF Nat} (shape : Shape f) : (LocalBinary.start f).1 = [] :=
  List.filter_eq_nil_iff.mpr (fun r hr => by simp [LocalBinary.isBinary,(shape.1 r hr).1])

private theorem guard_catalog {f : CNF Nat} {l : Literal Nat} (present : l ∈ guards f) :
    [l,l.negate] ∈ StarConsequences.catalog f := by
  obtain ⟨r,used,seen⟩ := List.mem_flatten.mp (List.mem_dedup.mp present)
  have name : l.1 ∈ f.distinctVars :=
    CNF.mem_distinctVars.mpr (CNF.mem_vars.mpr ⟨r,(List.mem_filter.mp used).1,l.2,seen⟩)
  apply (StarConsequences.catalog_mem f _).mpr
  exact ⟨Nat.le_refl _,fun t h => by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> exact name⟩

theorem grow_only_complements {f k : CNF Nat} (shape : Shape f) (scope : k ⊆ StarConsequences.catalog f)
    (valid : ∀ r ∈ k, Taut r) (r : Clause Nat) :
    r ∈ grow (setup f) k ↔ r ∈ k ∨ ∃ l ∈ guards f, r = [l,l.negate] := by
  have width : ∀ row ∈ f, row.length ≤ 3 := fun row h => (shape.1 row h).1.le
  rw [grow_mem width scope]
  constructor
  · rintro ⟨inCatalog,old | ⟨l,present,anchor,consequence⟩⟩
    · exact Or.inl old
    · refine Or.inr ⟨l,present,(anchored_taut anchor).mp ?_⟩
      intro a
      have few : (support r).card ≤ 2 := by
        have narrow := ((StarConsequences.catalog_mem f r).mp inCatalog).1
        exact (List.toFinset_card_le (r.map Prod.fst)).trans (by simpa using narrow)
      have atGuard : l.1 ∈ support r := by
        apply support_mem.mpr
        exact ⟨l,by rcases anchor with rfl | ⟨_,rfl⟩ <;> exact List.mem_cons_self,rfl⟩
      obtain ⟨b,yes,agrees⟩ := extends_pinned_star shape l (support r) few atGuard a
      have core : ((LocalBinary.start f).1 ++ k : CNF Nat).eval b = true := by
        rw [base_empty shape,List.nil_append]
        exact (CNF.eval_eq_true_iff ..).mpr fun row h => valid row h b
      have equal : r.eval b = r.eval a := Clause.eval_congr fun t h => agrees t.1 (support_mem.mpr ⟨t,h,rfl⟩)
      exact equal.symm.trans (consequence b core yes)
  · rintro (old | ⟨l,present,rfl⟩)
    · exact ⟨scope old,Or.inl old⟩
    · have anchor : Anchored l [l,l.negate] := Or.inr ⟨l.negate,rfl⟩
      exact ⟨guard_catalog present,Or.inr ⟨l,present,anchor,fun a _ _ => (anchored_taut anchor).mpr rfl a⟩⟩

theorem first_only_complements {f : CNF Nat} (shape : Shape f) (r : Clause Nat) :
    r ∈ grow (setup f) [] ↔ ∃ l ∈ guards f, r = [l,l.negate] := by
  simpa only [List.not_mem_nil,false_or] using
    grow_only_complements shape (List.nil_subset _) (fun _ h => (List.not_mem_nil h).elim) r

theorem first_fixed {f : CNF Nat} (shape : Shape f) :
    grow (setup f) (grow (setup f) []) = grow (setup f) [] := by
  let one := grow (setup f) []
  have taut (r : Clause Nat) (used : r ∈ one) : Taut r := by
    obtain ⟨l,_,eq⟩ := (first_only_complements shape r).mp used
    exact (anchored_taut (Or.inr ⟨l.negate,eq⟩)).mpr eq
  have unchanged (r : Clause Nat) : r ∈ grow (setup f) one ↔ r ∈ one := by
    rw [grow_only_complements shape (grow_sublist (setup f) []).subset taut,(first_only_complements shape r).symm]
    exact ⟨fun h => h.elim id id,Or.inl⟩
  change (StarConsequences.catalog f).filter (keep (reports (setup f) one) one) =
    (StarConsequences.catalog f).filter (keep (reports (setup f) []) [])
  apply List.filter_congr
  intro r used
  apply Bool.eq_iff_iff.mpr
  have inSetup : r ∈ (setup f).2.2 := used
  simpa only [one,grow,List.mem_filter,inSetup,true_and] using unchanged r

theorem closure_one_round {f : CNF Nat} (shape : Shape f) : closure f = grow (setup f) [] := by
  have present : [] ∈ StarConsequences.catalog f := (StarConsequences.catalog_mem f []).mpr (by simp)
  have pos : 0 < (StarConsequences.catalog f).length := List.length_pos_of_mem present
  obtain ⟨n,fuel⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  unfold closure rounds
  rw [fuel,Function.iterate_succ_apply,Function.iterate_fixed (first_fixed shape)]

theorem closure_only_complements {f : CNF Nat} (shape : Shape f) (r : Clause Nat) :
    r ∈ closure f ↔ ∃ l ∈ guards f, r = [l,l.negate] := by
  rw [closure_one_round shape,first_only_complements shape]

theorem closure_taut {f : CNF Nat} (shape : Shape f) :
    ∀ r ∈ closure f, Taut r := by
  intro r used
  obtain ⟨l,_,eq⟩ := (closure_only_complements shape r).mp used
  exact (anchored_taut (Or.inr ⟨l.negate,eq⟩)).mpr eq

end CanonicalResidual.GuardedLayerCut.Bank.Horn.Branch.Board.Components.PortFactor.Ternary.VetoPair.Star.Linear
