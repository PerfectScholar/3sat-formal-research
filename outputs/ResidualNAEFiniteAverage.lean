import ResidualChoiceAffinePairNAEBarrierNative
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Bounds

/-! Finite averages for independently sampled coordinates. -/
namespace CanonicalResidual.NAE.FiniteAverage

open scoped BigOperators
open Finset

noncomputable def avg {V : Type} [Fintype V] (value : V → ℚ) : ℚ :=
  (∑ v, value v) / Fintype.card V

noncomputable def indicator (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

theorem indicator_nonneg (p : Prop) : 0 ≤ indicator p := by
  classical
  unfold indicator
  split <;> norm_num

theorem avg_mono {V : Type} [Fintype V] {u v : V → ℚ} (le : ∀ a, u a ≤ v a) :
    avg u ≤ avg v := by
  unfold avg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => le x)) (by positivity)

theorem avg_const {V : Type} [Fintype V] [Nonempty V] (x : ℚ) :
    avg (fun _ : V => x) = x := by
  have nonzero : (Fintype.card V : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [avg,Finset.sum_const,nsmul_eq_mul,nonzero,mul_div_cancel_left₀]

theorem avg_add {V : Type} [Fintype V] (u v : V → ℚ) :
    avg (fun x => u x + v x) = avg u + avg v := by
  simp only [avg,Finset.sum_add_distrib,add_div]

theorem avg_mul_left {V : Type} [Fintype V] (r : ℚ) (f : V → ℚ) :
    avg (fun x => r * f x) = r * avg f := by
  rw [avg,avg,← Finset.mul_sum,mul_div_assoc]

theorem avg_div {V : Type} [Fintype V] (f : V → ℚ) (r : ℚ) :
    avg (fun x => f x / r) = avg f / r := by
  simpa only [div_eq_mul_inv,mul_comm] using avg_mul_left r⁻¹ f

theorem avg_sum {V I : Type} [Fintype V] (s : Finset I) (f : I → V → ℚ) :
    avg (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, avg (f i) := by
  simp only [avg]
  rw [Finset.sum_comm,Finset.sum_div]

theorem sum_indicator {V : Type} (s : Finset V) (p : V → Prop) [DecidablePred p] :
    (∑ a ∈ s, indicator (p a)) = ((s.filter p).card : ℚ) := by
  calc
    _ = ∑ a ∈ s.filter p, indicator (p a) :=
      (Finset.sum_subset (Finset.filter_subset _ _) (fun a ha no =>
        show indicator (p a) = 0 from ite_eq_right (fun yes => no (Finset.mem_filter.mpr ⟨ha,yes⟩)))).symm
    _ = ∑ _a ∈ s.filter p, (1 : ℚ) :=
      Finset.sum_congr rfl (fun a ha => show indicator (p a) = 1 from ite_eq_left (Finset.mem_filter.mp ha).2)
    _ = _ := by simp

theorem avg_card_filter {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    avg (fun v => indicator (p v)) = ((univ.filter p).card : ℚ) / Fintype.card V := by
  rw [avg,sum_indicator]

theorem avg_product {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] (w : I → V → ℚ) :
    avg (fun f : I → V => ∏ i, w i (f i)) = ∏ i, avg (w i) := by
  classical
  change (∑ f : I → V, ∏ i, w i (f i)) / (Fintype.card (I → V) : ℚ) = _
  rw [← Fintype.prod_sum (κ := fun _ : I => V) w]
  simp only [avg,Finset.prod_div_distrib,Fintype.card_fun,Nat.cast_pow,Finset.prod_const,Finset.card_univ]

theorem avg_cylinder {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]
    (slots : Finset I) (p : V → Prop) [DecidablePred p] :
    avg (fun f : I → V => indicator (∀ i ∈ slots, p (f i))) =
      (((univ.filter p).card : ℚ) / Fintype.card V) ^ slots.card := by
  classical
  have same (f : I → V) : indicator (∀ i ∈ slots, p (f i)) =
      ∏ i, (if i ∈ slots then indicator (p (f i)) else 1) := by
    rw [Fintype.prod_ite_mem]
    by_cases all : ∀ i ∈ slots, p (f i)
    · rw [show indicator (∀ i ∈ slots, p (f i)) = 1 from ite_eq_left all]
      apply (Finset.prod_eq_one ?_).symm
      intro i hi
      simp [indicator,all i hi]
    · rw [show indicator (∀ i ∈ slots, p (f i)) = 0 from ite_eq_right all]
      push Not at all
      obtain ⟨i,hi,no⟩ := all
      exact (Finset.prod_eq_zero hi (show indicator (p (f i)) = 0 from ite_eq_right no)).symm
  simp_rw [same]
  rw [avg_product (fun i v => if i ∈ slots then indicator (p v) else 1)]
  have each (i : I) : avg (fun v => if i ∈ slots then indicator (p v) else 1) =
      if i ∈ slots then ((univ.filter p).card : ℚ) / Fintype.card V else 1 := by
    by_cases used : i ∈ slots
    · simpa only [ite_eq_left used] using avg_card_filter p
    · simpa only [ite_eq_right used] using (avg_const (V := V) 1)
  simp_rw [each]
  rw [Fintype.prod_ite_mem,Finset.prod_const]

theorem exists_below {V : Type} [Fintype V] [Nonempty V] {f : V → ℚ} {k : ℚ}
    (lt : avg f < k) : ∃ x, f x < k := by
  by_contra! no
  have bound := avg_mono no
  rw [avg_const] at bound
  exact (not_le_of_gt lt) bound

end CanonicalResidual.NAE.FiniteAverage
