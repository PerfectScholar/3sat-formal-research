import ResidualPhaseProductSeedsDecision
import Mathlib.Data.ZMod.Basic

namespace CanonicalResidual.ProjectionWidth.ProductParityInvariant

open Cslib.Logic.PL
open ProductZone (Entry)
open ProductPlan (Table)
open scoped BigOperators

abbrev Equation := Finset Nat × ZMod 2
abbrev Key := ProductAlphabet.Key

def bit (b : Bool) : ZMod 2 := if b then 1 else 0

def tally (s : Finset Nat) (a : Nat → Bool) : ZMod 2 := ∑ v ∈ s, bit (a v)

def delta (s t : Finset Nat) : Finset Nat := (s \ t) ∪ (t \ s)

def addEquation (p q : Equation) : Equation := (delta p.1 q.1,p.2 + q.2)

def Good (rules : List Equation) (dom : Finset Nat) (a : Nat → Bool) : Prop :=
  ∀ q ∈ rules, q.1 ⊆ dom → tally q.1 a = q.2

def ClosedPairs (rules : List Equation) : Prop :=
  ∀ p ∈ rules, ∀ q ∈ rules, (p.1 ∪ q.1).card ≤ 5 → addEquation p q ∈ rules

theorem tally_congr (s : Finset Nat) {a b : Nat → Bool}
    (h : ∀ v ∈ s, a v = b v) : tally s a = tally s b := by
  unfold tally
  exact Finset.sum_congr rfl (fun v hv => congrArg bit (h v hv))

private theorem char_two (x : ZMod 2) : x + x = 0 := by
  have two : (2 : ZMod 2) = 0 := by decide
  rw [← two_mul,two,zero_mul]

theorem tally_delta (s t : Finset Nat) (a : Nat → Bool) :
    tally (delta s t) a = tally s a + tally t a := by
  let c := s ∩ t
  let left := s \ t
  let right := t \ s
  have sCut : left ∪ c = s := by
    ext v
    simp only [left,c,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    by_cases h : v ∈ t <;> simp [h]
  have tCut : right ∪ c = t := by
    ext v
    simp only [right,c,Finset.mem_union,Finset.mem_sdiff,Finset.mem_inter]
    by_cases h : v ∈ s <;> simp [h]
  have first : Disjoint left c := Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).2)
  have second : Disjoint right c := Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp k).1)
  have separate : Disjoint left right := Finset.disjoint_left.mpr
    (fun _ h k => (Finset.mem_sdiff.mp h).2 (Finset.mem_sdiff.mp k).1)
  change tally (left ∪ right) a = tally s a + tally t a
  rw [← sCut,← tCut]
  unfold tally
  rw [Finset.sum_union separate,Finset.sum_union first,Finset.sum_union second]
  let x : ZMod 2 := ∑ v ∈ left, bit (a v)
  let y : ZMod 2 := ∑ v ∈ right, bit (a v)
  let k : ZMod 2 := ∑ v ∈ c, bit (a v)
  change x + y = (x + k) + (y + k)
  calc
    x + y = (x + y) + (k+k) := by rw [char_two,add_zero]
    _ = _ := by ac_rfl

theorem restrict_good {rules : List Equation} {s t : Finset Nat} {a : Nat → Bool}
    (small : s ⊆ t) (valid : Good rules t a) : Good rules s a :=
  fun p hp inside => valid p hp (inside.trans small)

private theorem moved_agrees {a : Nat → Bool} {p v : Nat} (b : Bool) (away : v ≠ p) :
    Function.update a p b v = a v := Function.update_of_ne away b a

private theorem changed_tally (s : Finset Nat) (a : Nat → Bool) {v : Nat} (live : v ∈ s) :
    tally s (Function.update a v true) = tally s (Function.update a v false) + 1 := by
  have rest : tally (s.erase v) (Function.update a v true) =
      tally (s.erase v) (Function.update a v false) :=
    tally_congr _ (fun i hi => (moved_agrees true (Finset.mem_erase.mp hi).1).trans
      (moved_agrees false (Finset.mem_erase.mp hi).1).symm)
  have erase (b : Bool) : tally (s.erase v) (Function.update a v b) + bit b =
      tally s (Function.update a v b) := by
    unfold tally
    simpa only [Function.update_self] using
      Finset.sum_erase_add s (fun p => bit (Function.update a v b p)) live
  rw [← erase true,← erase false,rest]
  simp [bit]

private theorem other_bit {x y : ZMod 2} (neq : x ≠ y) : x + 1 = y := by
  fin_cases x <;> fin_cases y <;> first
  | contradiction
  | exact (show (0 : ZMod 2) + 1 = 1 by decide)
  | exact (show (1 : ZMod 2) + 1 = 0 by decide)

private theorem violated {rules : List Equation} {s : Finset Nat} {a : Nat → Bool}
    (bad : ¬ Good rules s a) : ∃ q ∈ rules, q.1 ⊆ s ∧ tally q.1 a ≠ q.2 := by
  classical
  unfold Good at bad
  push Not at bad
  exact bad

theorem extend_good {rules : List Equation} (closed : ClosedPairs rules) {s : Finset Nat}
    (small : s.card ≤ 4) {a : Nat → Bool} (valid : Good rules s a) {v : Nat} (fresh : v ∉ s) :
    ∃ b : Bool, Good rules (insert v s) (Function.update a v b) := by
  classical
  by_contra! no
  obtain ⟨p,hp,ps,fail₀⟩ := violated (no false)
  obtain ⟨q,hq,qs,fail₁⟩ := violated (no true)
  have needed (b : Bool) (r : Equation) (hr : r ∈ rules) (rs : r.1 ⊆ insert v s)
      (fail : tally r.1 (Function.update a v b) ≠ r.2) : v ∈ r.1 := by
    by_contra away
    have subset : r.1 ⊆ s := by
      intro w hw
      exact (Finset.mem_insert.mp (rs hw)).resolve_left (fun eq => away (eq ▸ hw))
    apply fail
    exact (tally_congr r.1 (fun w hw => moved_agrees (a := a) (p := v) (v := w) b
      (fun eq => away (by simpa only [eq] using hw)))).trans
      (valid r hr subset)
  have vp := needed false p hp ps fail₀
  have vq := needed true q hq qs fail₁
  have joined : (p.1 ∪ q.1).card ≤ 5 :=
    (Finset.card_le_card (Finset.union_subset ps qs)).trans (by rw [Finset.card_insert_of_notMem fresh]; omega)
  have hd : addEquation p q ∈ rules := closed p hp q hq joined
  have stays : delta p.1 q.1 ⊆ s := by
    intro w hw
    rcases Finset.mem_union.mp hw with left | right
    · obtain ⟨inP,outQ⟩ := Finset.mem_sdiff.mp left
      exact (Finset.mem_insert.mp (ps inP)).resolve_left (fun eq => outQ (eq ▸ vq))
    · obtain ⟨inQ,outP⟩ := Finset.mem_sdiff.mp right
      exact (Finset.mem_insert.mp (qs inQ)).resolve_left (fun eq => outP (eq ▸ vp))
  have same : tally (delta p.1 q.1) (Function.update a v false) = p.2 + q.2 :=
    (tally_congr _ (fun w hw => moved_agrees (a := a) (p := v) (v := w) false
      (fun eq => fresh (by simpa only [eq] using stays hw)))).trans (valid _ hd stays)
  rw [tally_delta] at same
  have failOther : tally q.1 (Function.update a v false) ≠ q.2 := by
    intro eq
    rw [eq,add_left_inj] at same
    exact fail₀ same
  apply fail₁
  exact (changed_tally q.1 a vq).trans (other_bit failOther)

def support (r : Clause Nat) : Finset Nat := (r.map Prod.fst).toFinset

theorem mem_support {r : Clause Nat} {v : Nat} :
    v ∈ support r ↔ ∃ l ∈ r, l.1 = v := by
  simp only [support,List.mem_toFinset,List.mem_map]

theorem support_mono {p q : Clause Nat} (sub : p ⊆ q) : support p ⊆ support q := by
  intro v hv
  obtain ⟨l,hl,eq⟩ := mem_support.mp hv
  exact mem_support.mpr ⟨l,sub hl,eq⟩

theorem support_card (r : Clause Nat) : (support r).card ≤ r.length := by
  simpa only [support,List.length_map] using List.toFinset_card_le (r.map Prod.fst)

def ValidClause (rules : List Equation) (r : Clause Nat) : Prop :=
  ∀ a, Good rules (support r) a → r.eval a = true

theorem validate_subsumption {rules : List Equation} {p q : Clause Nat} (incl : p ⊆ q)
    (valid : ValidClause rules p) : ValidClause rules q := by
  intro a good
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have prior : p.eval a = false := Unate.clause_failed.mpr
    (fun l hl => Unate.clause_failed.mp bad l (incl hl))
  exact Bool.false_ne_true (prior.symm.trans (valid a (restrict_good (support_mono incl) good)))

theorem validate_split {rules : List Equation} (closed : ClosedPairs rules)
    {p q r : Clause Nat} {v : Nat} (wide : r.length ≤ 4)
    (lo : p ⊆ (v,false)::r) (hi : q ⊆ (v,true)::r)
    (lhs : ValidClause rules p) (rhs : ValidClause rules q) :
    ValidClause rules r := by
  classical
  intro a good
  apply Bool.eq_true_of_not_eq_false
  intro bad
  have both : ∃ b : Nat → Bool, Good rules (insert v (support r)) b ∧ r.eval b = false := by
    by_cases prior : v ∈ support r
    · exact ⟨a,by simpa only [Finset.insert_eq_of_mem prior] using good,bad⟩
    · obtain ⟨bit,valid⟩ := extend_good closed ((support_card r).trans wide) good prior
      refine ⟨Function.update a v bit,valid,Unate.clause_failed.mpr ?_⟩
      intro l hl
      have outside : l.1 ≠ v := fun eq => prior (mem_support.mpr ⟨l,hl,eq⟩)
      simpa only [Literal.eval,moved_agrees bit outside] using Unate.clause_failed.mp bad l hl
  obtain ⟨b,valid,failed⟩ := both
  have frame (c : Bool) : support ((v,c)::r) ⊆ insert v (support r) := by
    intro n hn
    obtain ⟨l,hl,eq⟩ := mem_support.mp hn
    rcases List.mem_cons.mp hl with rfl | later
    · exact Finset.mem_insert.mpr (.inl eq.symm)
    · exact Finset.mem_insert.mpr (.inr (mem_support.mpr ⟨l,later,eq⟩))
  cases value : b v
  · have trial : Clause.eval b ((v,true)::r) = false := by simp [Clause.eval_cons,Literal.eval,value,failed]
    have denied : q.eval b = false := Unate.clause_failed.mpr
      (fun l hl => Unate.clause_failed.mp trial l (hi hl))
    exact Bool.false_ne_true (denied.symm.trans (rhs b (restrict_good ((support_mono hi).trans (frame true)) valid)))
  · have trial : Clause.eval b ((v,false)::r) = false := by simp [Clause.eval_cons,Literal.eval,value,failed]
    have denied : p.eval b = false := Unate.clause_failed.mpr
      (fun l hl => Unate.clause_failed.mp trial l (lo hl))
    exact Bool.false_ne_true (denied.symm.trans (lhs b (restrict_good ((support_mono lo).trans (frame false)) valid)))

theorem all_derivations_valid {rules : List Equation} (closed : ClosedPairs rules)
    {u : List Key} {ts : Table} (width : ∀ q ∈ u, q.2.length ≤ 4)
    (initial : ∀ q, (q,some true) ∈ ts → ValidClause rules q.2) :
    ∀ q, ProductAlphabet.Derives u ts q → ValidClause rules q.2 := by
  intro q proof
  induction proof with
  | initial hit =>
    obtain ⟨⟨p,b⟩,live,test⟩ := List.any_eq_true.mp (List.mem_filter.mp hit).2
    simp only [ProductPlan.coversYes,Bool.and_eq_true,beq_iff_eq,ProductPlan.subsetCheck_exact] at test
    obtain ⟨⟨_,rfl⟩,incl⟩ := test
    exact validate_subsumption incl (initial p live)
  | weaken _ rel _ earlier =>
    exact validate_subsumption
      ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp rel).2) earlier
  | resolve live _ lo hi _ _ left right =>
    exact validate_split closed (width _ live)
      ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp lo).2)
      ((ProductPlan.subsetCheck_exact _ _).mp (Bool.and_eq_true_iff.mp hi).2) left right

end CanonicalResidual.ProjectionWidth.ProductParityInvariant

#print axioms CanonicalResidual.ProjectionWidth.ProductParityInvariant.extend_good
#print axioms CanonicalResidual.ProjectionWidth.ProductParityInvariant.validate_split
#print axioms CanonicalResidual.ProjectionWidth.ProductParityInvariant.all_derivations_valid
