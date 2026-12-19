import ResidualPhaseProfileBudget
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The optimal ternary clause count for this projection with one hidden bit is quadratic. -/
namespace CanonicalResidual.PhaseProfileBudget

open Cslib.Logic.PL
open scoped BigOperators

abbrev Triples (n : Nat) := Fin 3 → Fin n

def ExistsBit (g : CNF Nat) (z : Nat) (a : Nat → Bool) : Prop :=
  ∃ b : Bool, g.eval (Function.update a z b) = true

private def touched (z : Nat) (r : Clause Nat) : Prop := z ∈ r.map Prod.fst

private def colors (n : Nat) (r : Clause Nat) : Finset (Fin 3) :=
  Finset.univ.filter fun c => ∃ i : Fin n, (cell (c,i),false) ∈ r

private theorem mem_colors {n : Nat} {r : Clause Nat} {c : Fin 3} :
    c ∈ colors n r ↔ ∃ i : Fin n, (cell (c,i),false) ∈ r := by
  simp [colors]

private def fails (z : Nat) (r : Clause Nat) {n : Nat} (t : Triples n) (b : Bool) : Prop :=
  r.eval (Function.update (rejection t) z b) = false

private noncomputable def caught (n z : Nat) (r : Clause Nat) : Finset (Triples n) := by
  classical
  exact Finset.univ.filter fun t => ∃ b, fails z r t b

private theorem mem_caught {n z : Nat} {r : Clause Nat} {t : Triples n} :
    t ∈ caught n z r ↔ ∃ b, fails z r t b := by
  classical
  simp [caught]

private theorem false_literal {r : Clause Nat} {a : Nat → Bool} (hf : r.eval a = false)
    {l : Literal Nat} (hl : l ∈ r) : a l.1 ≠ l.2 := fun yes =>
  Bool.false_ne_true (hf.symm.trans ((Clause.eval_eq_true_iff ..).mpr ⟨l,hl,yes⟩))

private theorem fail_ignores_bit {n z : Nat} {r : Clause Nat} (away : ¬ touched z r)
    {t : Triples n} {b : Bool} (hf : fails z r t b) (c : Bool) : fails z r t c := by
  apply Bool.eq_false_iff.mpr
  rintro h
  obtain ⟨l,hl,yes⟩ := (Clause.eval_eq_true_iff ..).mp h
  have diff : l.1 ≠ z := fun eq => away (eq ▸ List.mem_map_of_mem hl)
  apply false_literal hf hl
  simpa only [Function.update_of_ne diff] using yes

private theorem guarded_fail_distinct {n z : Nat} {r s : Clause Nat} (hit : touched z r)
    {t : Triples n} (h₀ : fails z r t false) (h₁ : fails z s t true) : r ≠ s := by
  rintro rfl
  obtain ⟨⟨v,b⟩,seen,rfl⟩ := List.mem_map.mp hit
  cases b
  · exact false_literal h₀ seen (by simp)
  · exact false_literal h₁ seen (by simp)

private theorem zero_after_flip {n : Nat} (t : Triples n) (c : Fin 3) :
    ZeroColor n c (Function.update (rejection t) (cell (c,t c)) false) := by
  intro i
  by_cases same : i = t c
  · simp [same]
  · have diff : cell (c,i) ≠ cell (c,t c) := fun eq =>
      same (congrArg Prod.snd (cell_injective n eq))
    rw [Function.update_of_ne diff]
    exact Bool.eq_false_iff.mpr fun yes => same (true_at_cell yes).symm

private theorem revived_literal {n z : Nat} (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    {r : Clause Nat} {t : Triples n} {c : Fin 3} {b : Bool} (hf : fails z r t b)
    (ht : r.eval (Function.update (Function.update (rejection t) (cell (c,t c)) false) z b) = true) :
    (cell (c,t c),false) ∈ r := by
  obtain ⟨⟨v,s⟩,hl,truth⟩ := (Clause.eval_eq_true_iff ..).mp ht
  have diff : v = cell (c,t c) := by
    by_contra other
    apply false_literal hf hl
    change Function.update (Function.update (rejection t) (cell (c,t c)) false) z b v = s at truth
    by_cases hit : v = z
    · simpa [hit] using truth
    · simpa only [Function.update_of_ne hit,Function.update_of_ne other] using truth
  subst v
  have sign : false = s := by simpa [Function.update_of_ne (away (c,t c))] using truth
  cases sign
  exact hl

private theorem cover_colors {n z : Nat} {g : CNF Nat}
    (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    (exactForm : ∀ a, ExistsBit g z a ↔ Relation n a)
    {r s : Clause Nat} (hr : r ∈ g) (hs : s ∈ g) {t : Triples n}
    (h₀ : fails z r t false) (h₁ : fails z s t true) (c : Fin 3) :
    (cell (c,t c),false) ∈ r ∨ (cell (c,t c),false) ∈ s := by
  obtain ⟨b,model⟩ := (exactForm _).mpr ⟨c,zero_after_flip t c⟩
  cases b
  · exact .inl (revived_literal away h₀ ((CNF.eval_eq_true_iff ..).mp model r hr))
  · exact .inr (revived_literal away h₁ ((CNF.eval_eq_true_iff ..).mp model s hs))

private theorem guarded_colors {n z : Nat} (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    {r : Clause Nat} (guard : touched z r) (wide : r.length ≤ 3) : (colors n r).card ≤ 2 := by
  classical
  obtain ⟨l,hl,hz⟩ := List.mem_map.mp guard
  let lit (c : ↥(colors n r)) : Literal Nat := (cell (c.1,(mem_colors.mp c.2).choose),false)
  have injective : Function.Injective lit := fun x y hx =>
    Subtype.ext (congrArg Prod.fst (cell_injective n (congrArg Prod.fst hx)))
  let used := (colors n r).attach.image lit
  have count : used.card = (colors n r).card := by
    rw [Finset.card_image_of_injective _ injective,Finset.card_attach]
  have fresh : l ∉ used := by
    intro h
    obtain ⟨c,_,eq⟩ := Finset.mem_image.mp h
    exact away (c.1,(mem_colors.mp c.2).choose) ((congrArg Prod.fst eq).trans hz)
  have sub : insert l used ⊆ r.toFinset := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact List.mem_toFinset.mpr hl
    · obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hk
      exact List.mem_toFinset.mpr (mem_colors.mp c.2).choose_spec
  have bound := (Finset.card_le_card sub).trans (List.toFinset_card_le r)
  rw [Finset.card_insert_of_notMem fresh,count] at bound
  omega

private theorem caught_card {n z : Nat} (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    (r : Clause Nat) : (caught n z r).card ≤ n ^ (3 - (colors n r).card) := by
  classical
  let rest := (colors n r)ᶜ
  let keep (t : Triples n) (c : ↥rest) := t c.1
  have injective : Set.InjOn keep (caught n z r) := by
    intro t ht u hu same
    funext c
    by_cases used : c ∈ colors n r
    · obtain ⟨i,hi⟩ := mem_colors.mp used
      have atCell (v : Triples n) (hv : v ∈ caught n z r) : v c = i := by
        obtain ⟨b,miss⟩ := mem_caught.mp hv
        apply true_at_cell
        apply Bool.eq_true_of_not_eq_false
        intro no
        apply false_literal miss hi
        simpa only [Function.update_of_ne (away (c,i))] using no
      exact (atCell t ht).trans (atCell u hu).symm
    · exact congrFun same ⟨c,Finset.mem_compl.mpr used⟩
  calc
    (caught n z r).card = ((caught n z r).image keep).card :=
      (Finset.card_image_of_injOn injective).symm
    _ ≤ Fintype.card (↥rest → Fin n) := Finset.card_le_univ _
    _ = n ^ (3 - (colors n r).card) := by simp [rest]

private noncomputable def weight (n z : Nat) (r : Clause Nat) : Nat := by
  classical
  exact if touched z r then
    if 2 ≤ (colors n r).card then n else if 0 < (colors n r).card then 1 else 0
  else n+1

private noncomputable def score (n z : Nat) (r : Clause Nat) (t : Triples n) : Nat :=
  if t ∈ caught n z r then weight n z r else 0

private theorem row_total {n z : Nat} {g : CNF Nat} (two : 2 ≤ n)
    (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    (exactForm : ∀ a, ExistsBit g z a ↔ Relation n a) {r : Clause Nat} (hr : r ∈ g) :
    (∑ t : Triples n, score n z r t) ≤ n * n := by
  classical
  have total : (∑ t : Triples n, score n z r t) = (caught n z r).card * weight n z r := by
    have contained : Finset.univ.filter (· ∈ caught n z r) = caught n z r := by
      ext t
      simp
    simp only [score,← Finset.sum_filter,contained]
    exact Finset.sum_const_nat (fun _ _ => rfl)
  rw [total]
  have bound := caught_card away r
  by_cases guard : touched z r
  · by_cases many : 2 ≤ (colors n r).card
    · have exp : 3 - (colors n r).card ≤ 1 := by omega
      have size : (caught n z r).card ≤ n := bound.trans (by
        simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < n) exp)
      simpa only [weight,guard,ite_true,many] using Nat.mul_le_mul_right n size
    · by_cases some : 0 < (colors n r).card
      · have exp : 3 - (colors n r).card ≤ 2 := by omega
        have size := bound.trans (Nat.pow_le_pow_right (by omega : 0 < n) exp)
        simpa only [weight,guard,ite_true,many,ite_false,some,Nat.mul_one,pow_two] using size
      · simp [weight,guard,many,some]
  · have size : (caught n z r).card ≤ 1 := by
      by_cases inhabited : (caught n z r).Nonempty
      · obtain ⟨t,ht⟩ := inhabited
        obtain ⟨b,hb⟩ := mem_caught.mp ht
        have all : colors n r = Finset.univ := by
          apply Finset.eq_univ_of_forall
          intro c
          have h := cover_colors away exactForm hr hr
            (fail_ignores_bit guard hb false) (fail_ignores_bit guard hb true) c
          exact mem_colors.mpr ⟨t c,h.elim id id⟩
        simpa [all] using bound
      · simp [Finset.not_nonempty_iff_eq_empty.mp inhabited]
    have product := Nat.mul_le_mul_right (n+1) size
    simp only [weight,guard,ite_false,Nat.one_mul] at product ⊢
    exact product.trans (by nlinarith)

private theorem triple_total {n z : Nat} {g : CNF Nat} (two : 2 ≤ n)
    (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    (wide : ∀ r ∈ g, r.length ≤ 3)
    (exactForm : ∀ a, ExistsBit g z a ↔ Relation n a) (t : Triples n) :
    n + 1 ≤ ∑ r ∈ g.toFinset, score n z r t := by
  classical
  have witness (b : Bool) : ∃ r ∈ g, fails z r t b := by
    have no : g.eval (Function.update (rejection t) z b) ≠ true :=
      fun yes => rejection_misses t ((exactForm _).mp ⟨b,yes⟩)
    have missing := not_forall.mp (mt (CNF.eval_eq_true_iff ..).mpr no)
    obtain ⟨r,h⟩ := missing
    exact ⟨r,(not_imp.mp h).1,Bool.eq_false_iff.mpr (not_imp.mp h).2⟩
  obtain ⟨r,hr,h₀⟩ := witness false
  obtain ⟨s,hs,h₁⟩ := witness true
  have frame {q : Clause Nat} (hq : q ∈ g) (outside : ¬ touched z q) {b : Bool} (miss : fails z q t b) :
      n+1 ≤ ∑ p ∈ g.toFinset, score n z p t := by
    have eq : score n z q t = n+1 := by
      simp [score,weight,mem_caught.mpr ⟨b,miss⟩,outside]
    rw [← eq]
    exact Finset.single_le_sum (f := fun p => score n z p t) (fun _ _ => Nat.zero_le _)
      (List.mem_toFinset.mpr hq)
  by_cases guardR : touched z r
  · by_cases guardS : touched z s
    · have apart := guarded_fail_distinct guardR h₀ h₁
      have both : colors n r ∪ colors n s = Finset.univ := by
        apply Finset.eq_univ_of_forall
        intro c
        rcases cover_colors away exactForm hr hs h₀ h₁ c with left | right
        · exact Finset.mem_union_left _ (mem_colors.mpr ⟨t c,left⟩)
        · exact Finset.mem_union_right _ (mem_colors.mpr ⟨t c,right⟩)
      have sizes := Finset.card_union_le (colors n r) (colors n s)
      rw [both,Finset.card_univ,Fintype.card_fin] at sizes
      have capR := guarded_colors away guardR (wide r hr)
      have capS := guarded_colors away guardS (wide s hs)
      have posR : 0 < (colors n r).card := by omega
      have posS : 0 < (colors n s).card := by omega
      have scoreR : score n z r t = if 2 ≤ (colors n r).card then n else 1 := by
        simp [score,weight,mem_caught.mpr ⟨false,h₀⟩,guardR,posR]
      have scoreS : score n z s t = if 2 ≤ (colors n s).card then n else 1 := by
        simp [score,weight,mem_caught.mpr ⟨true,h₁⟩,guardS,posS]
      have sumCard : n+1 ≤ score n z r t + score n z s t := by
        rw [scoreR,scoreS]
        split <;> split <;> omega
      have subset : ({r,s} : Finset (Clause Nat)) ⊆ g.toFinset := by
        intro p hp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact List.mem_toFinset.mpr hr
        · exact List.mem_toFinset.mpr hs
      have sumBound := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p => score n z p t)
        subset (fun _ _ _ => Nat.zero_le _)
      exact sumCard.trans (by simpa [Finset.sum_pair apart] using sumBound)
    · exact frame hs guardS h₁
  · exact frame hr guardR h₀

theorem oneBit_count_lower {n z : Nat} (two : 2 ≤ n) (g : CNF Nat)
    (away : ∀ i : Fin 3 × Fin n, cell i ≠ z)
    (wide : ∀ r ∈ g, r.length ≤ 3)
    (exactForm : ∀ a, ExistsBit g z a ↔ Relation n a) : n*n + n ≤ g.length := by
  classical
  have totals : (n+1) * n^3 ≤ g.length * (n*n) := by
    calc
      (n+1) * n^3 = ∑ _ : Triples n, (n+1) := by simp [Nat.mul_comm]
      _ ≤ ∑ t : Triples n, ∑ r ∈ g.toFinset, score n z r t :=
        Finset.sum_le_sum (fun t _ => triple_total two away wide exactForm t)
      _ = ∑ r ∈ g.toFinset, ∑ t : Triples n, score n z r t := Finset.sum_comm
      _ ≤ ∑ _ ∈ g.toFinset, (n*n) :=
        Finset.sum_le_sum (fun r hr => row_total two away exactForm (List.mem_toFinset.mp hr))
      _ ≤ g.length * (n*n) := by
        rw [Finset.sum_const_nat (fun _ _ => rfl)]
        exact Nat.mul_le_mul_right (n*n) (List.toFinset_card_le g)
  have algebra : (n+1) * n^3 = (n*n+n) * (n*n) := by ring
  rw [algebra] at totals
  exact Nat.le_of_mul_le_mul_right totals (by positivity)

end CanonicalResidual.PhaseProfileBudget

#print axioms CanonicalResidual.PhaseProfileBudget.oneBit_count_lower
