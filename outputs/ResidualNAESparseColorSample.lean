import ResidualNAEFiniteAverage

/-! Sample many independent triples so each two-coloring leaves many monochromatic triples. -/
namespace CanonicalResidual.NAE.SparseConstruction

open FiniteAverage
open scoped BigOperators
open Finset

abbrev Triple (n : Nat) := Fin n × Fin n × Fin n
abbrev Sample (n m : Nat) := Fin m → Triple n

def trials (n : Nat) : Nat := 432 * (4 * n)

abbrev Proper {n : Nat} (t : Triple n) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

abbrev Mono {n : Nat} (color : Fin n → Bool) (t : Triple n) : Prop :=
  color t.1 = color t.2.1 ∧ color t.1 = color t.2.2

abbrev Hit {n : Nat} (color : Fin n → Bool) (t : Triple n) : Prop := Proper t ∧ Mono color t

def hits {n m : Nat} (f : Sample n m) (color : Fin n → Bool) : Finset (Fin m) :=
  univ.filter (fun i => Hit color (f i))

@[simp] theorem card_triple (n : Nat) : Fintype.card (Triple n) = n^3 := by
  simp only [Fintype.card_prod,Fintype.card_fin]
  ring

private theorem split_color {q : Nat} (color : Fin (6*q) → Bool) :
    ∃ b, 3*q ≤ (univ.filter (fun v => color v = b)).card := by
  by_cases large : 3*q ≤ (univ.filter (fun v => color v = true)).card
  · exact ⟨true,large⟩
  · refine ⟨false,?_⟩
    let yes := (univ : Finset (Fin (6*q))).filter (fun v => color v = true)
    have diff : (univ : Finset (Fin (6*q))) \ yes = univ.filter (fun v => color v = false) := by
      ext v
      cases h : color v <;> simp [yes,h]
    have count := Finset.card_sdiff_of_subset (s := yes) (t := (univ : Finset (Fin (6*q)))) (subset_univ _)
    rw [diff,card_univ,Fintype.card_fin] at count
    change ¬ 3*q ≤ yes.card at large
    omega

private theorem many_hits {q : Nat} (color : Fin (6*q) → Bool) :
    q^3 ≤ (univ.filter (Hit color)).card := by
  obtain ⟨b,major⟩ := split_color color
  let s := univ.filter (fun v => color v = b)
  change 3*q ≤ s.card at major
  obtain ⟨x,xs,xq⟩ := Finset.exists_subset_card_eq (show q ≤ s.card by omega)
  have tail := Finset.card_sdiff_of_subset xs
  obtain ⟨y,ys,yq⟩ := Finset.exists_subset_card_eq (show q ≤ (s \ x).card by omega)
  have all : x ∪ y ⊆ s := Finset.union_subset xs (ys.trans Finset.sdiff_subset)
  have limit : (x ∪ y).card ≤ 2*q := (Finset.card_union_le _ _).trans (by omega)
  have rest := Finset.card_sdiff_of_subset all
  obtain ⟨z,zs,zq⟩ := Finset.exists_subset_card_eq (show q ≤ (s \ (x ∪ y)).card by omega)
  have sub : x ×ˢ (y ×ˢ z) ⊆ univ.filter (Hit color) := by
    rintro ⟨u,v,w⟩ used
    have used' := Finset.mem_product.mp used
    have hu := used'.1
    have hv := (Finset.mem_product.mp used'.2).1
    have hw := (Finset.mem_product.mp used'.2).2
    have vside := Finset.mem_sdiff.mp (ys hv)
    have wside := Finset.mem_sdiff.mp (zs hw)
    have cu := (Finset.mem_filter.mp (xs hu)).2
    have cv := (Finset.mem_filter.mp vside.1).2
    have cw := (Finset.mem_filter.mp wside.1).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    exact ⟨⟨fun e => vside.2 (e ▸ hu),
      fun e => wside.2 (Finset.mem_union_left _ (e ▸ hu)),
      fun e => wside.2 (Finset.mem_union_right _ (e ▸ hv))⟩,cu.trans cv.symm,cu.trans cw.symm⟩
  have count := Finset.card_le_card sub
  rw [Finset.card_product,Finset.card_product,xq,yq,zq] at count
  simpa only [pow_succ,pow_zero,one_mul,Nat.mul_assoc] using count

private noncomputable def weight {n : Nat} (color : Fin n → Bool) (t : Triple n) : ℚ :=
  if Hit color t then 1/2 else 1

private theorem avg_weight {q : Nat} (positive : 0 < q) (color : Fin (6*q) → Bool) :
    avg (weight color) ≤ (431/432 : ℚ) := by
  classical
  have positiveN : 0 < Fintype.card (Triple (6*q)) := by rw [card_triple]; positivity
  have lift : (1/216 : ℚ) ≤ avg (fun t => indicator (Hit color t)) := by
    rw [avg_card_filter,le_div_iff₀ (by exact_mod_cast positiveN)]
    have count : (q : ℚ)^3 ≤ ((univ.filter (Hit color)).card : ℚ) := by exact_mod_cast many_hits color
    rw [card_triple,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
    calc
      (1/216 : ℚ) * (6 * (q : ℚ))^3 = (q : ℚ)^3 := by ring
      _ ≤ _ := count
  have val : weight color = fun t => (1 : ℚ) + (-1/2) * indicator (Hit color t) := by
    funext t
    by_cases hit : Hit color t
    · rw [show weight color t = 1/2 from ite_eq_left hit,show indicator (Hit color t) = 1 from ite_eq_left hit]
      norm_num
    · rw [show weight color t = 1 from ite_eq_right hit,show indicator (Hit color t) = 0 from ite_eq_right hit]
      norm_num
  have inhabited : Nonempty (Triple (6*q)) := Fintype.card_pos_iff.mp positiveN
  rw [val,avg_add,avg_const,avg_mul_left]
  linarith

private theorem weight_product {n m : Nat} (color : Fin n → Bool) (f : Sample n m) :
    (∏ i, weight color (f i)) = (1/2 : ℚ)^(hits f color).card := by
  classical
  have sets : ∀ i : Fin m, Hit color (f i) ↔ i ∈ hits f color := by
    intro i
    simp [hits]
  simp only [weight,sets,Fintype.prod_ite_mem,Finset.prod_const]

private theorem decay : ((431/432 : ℚ)^432) ≤ 1/2 := by decide +kernel

theorem avg_few_hits {q : Nat} (positive : 0 < q) (color : Fin (6*q) → Bool) :
    avg (fun f : Sample (6*q) (trials (6*q)) => indicator ((hits f color).card ≤ 6*q)) ≤
      (1/2 : ℚ)^(3*(6*q)) := by
  classical
  let n := 6*q
  have pointwise (f : Sample n (trials n)) :
      indicator ((hits f color).card ≤ n) ≤ 2^n * ∏ i, weight color (f i) := by
    rw [weight_product]
    by_cases few : (hits f color).card ≤ n
    · have le := pow_le_pow_of_le_one (show 0 ≤ (1/2 : ℚ) by norm_num)
        (show (1/2 : ℚ) ≤ 1 by norm_num) few
      calc
        indicator ((hits f color).card ≤ n) = 1 := by simp [indicator,few]
        _ = (2 : ℚ)^n * (1/2 : ℚ)^n := by rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_left le (by positivity)
    · simp [indicator,few]
  have bound := avg_mono pointwise
  rw [avg_mul_left,avg_product] at bound
  refine bound.trans ?_
  have hn : 0 ≤ avg (weight color) := by
    unfold avg
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro t _
    unfold weight
    split <;> norm_num
  have hp : ∏ _i : Fin (trials n), avg (weight color) ≤ (431/432 : ℚ)^(trials n) := by
    simp only [Finset.prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_left₀ hn (avg_weight positive color) _
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans ?_
  change (2 : ℚ)^n * (431/432 : ℚ)^(432*(4*n)) ≤ _
  rw [pow_mul (431/432 : ℚ) 432 (4*n)]
  have powBound := pow_le_pow_left₀ (pow_nonneg (show (0 : ℚ) ≤ 431/432 by norm_num) 432) decay (4*n)
  refine (mul_le_mul_of_nonneg_left powBound (pow_nonneg (show (0 : ℚ) ≤ 2 by norm_num) n)).trans_eq ?_
  rw [show 4*n = n+3*n by omega,pow_add,← mul_assoc,← mul_pow]
  norm_num [n]

noncomputable def colorPenalty {n m : Nat} (f : Sample n m) : ℚ :=
  ∑ color : Fin n → Bool, indicator ((hits f color).card ≤ n)

theorem avg_colorPenalty {q : Nat} (positive : 0 < q) :
    avg (fun f : Sample (6*q) (trials (6*q)) => colorPenalty f) ≤ 1/4 := by
  classical
  let n := 6*q
  unfold colorPenalty
  rw [avg_sum]
  refine (Finset.sum_le_sum (fun color _ => avg_few_hits positive color)).trans ?_
  change (∑ _color : Fin n → Bool, (1/2 : ℚ)^(3*n)) ≤ 1/4
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  rw [show 3*n = n+2*n by omega,pow_add,← mul_assoc,← mul_pow]
  norm_num only [Nat.reduceDiv, one_pow,one_mul,show (2 : ℚ)*(1/2)=1 by norm_num]
  have twice : 2 ≤ 2*n := by dsimp [n]; omega
  exact (pow_le_pow_of_le_one (show 0 ≤ (1/2 : ℚ) by norm_num)
    (show (1/2 : ℚ) ≤ 1 by norm_num) twice).trans_eq (by norm_num)

theorem colorPenalty_nonneg {n m : Nat} (f : Sample n m) : 0 ≤ colorPenalty f :=
  Finset.sum_nonneg (fun _ _ => indicator_nonneg _)

theorem many_hits_of_smallPenalty {n m : Nat} {f : Sample n m} (small : colorPenalty f < 1)
    (color : Fin n → Bool) : n < (hits f color).card := by
  by_contra! few
  have member := Finset.single_le_sum (f := fun b : Fin n → Bool => indicator ((hits f b).card ≤ n))
      (fun _ _ => indicator_nonneg _) (Finset.mem_univ color)
  rw [show indicator ((hits f color).card ≤ n) = 1 by simp [indicator,few]] at member
  exact (not_le_of_gt small) member

end CanonicalResidual.NAE.SparseConstruction
