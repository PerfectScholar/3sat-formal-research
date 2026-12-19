import BooleanSquarefree

/-! Literal grouping before expansion of a Boolean product. -/

namespace BooleanSignedPatterns

open AffinePivotDefect (F₂)
open BooleanSquarefree
open scoped BigOperators

noncomputable section

structure Pattern (A : Type) where
  positive : Finset A
  negative : Finset A
deriving DecidableEq

variable {A : Type} [DecidableEq A]

def patternValue (x : A → F₂) (p : Pattern A) : F₂ :=
  term x p.positive * term (fun v => 1 - x v) p.negative

def expand (p : Pattern A) : NormalForm A :=
  if Disjoint p.positive p.negative then
    ∑ s ∈ p.negative.powerset, Finsupp.single (p.positive ∪ s) 1
  else 0

private theorem opp_pair (x : F₂) : x * (1 - x) = 0 := by
  rcases AffinePivotDefect.bit_cases x with h | h <;> simp [h]

private theorem bit_mul_self (x : F₂) : x * x = x := by
  rcases AffinePivotDefect.bit_cases x with h | h <;> simp [h]

private theorem term_insert (x : A → F₂) (v : A) (s : Finset A) :
    term x (insert v s) = x v * term x s := by
  by_cases h : v ∈ s
  · rw [Finset.insert_eq_of_mem h]
    have factor : term x s = x v * term x (s.erase v) := (Finset.mul_prod_erase s x h).symm
    rw [factor, ← mul_assoc, bit_mul_self]
  · exact Finset.prod_insert h

theorem value_expand (x : A → F₂) (p : Pattern A) : value x (expand p) = patternValue x p := by
  by_cases apart : Disjoint p.positive p.negative
  · have complement (i : A) : (1 - x i) = x i + 1 := by
      rw [sub_eq_add_neg, ZMod.neg_eq_self_mod_two, add_comm]
    simp only [expand, ite_eq_left apart, map_sum, value_single, one_mul, patternValue, term]
    simp_rw [complement]
    rw [Finset.prod_add_one, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    exact Finset.prod_union (apart.mono_right (Finset.mem_powerset.mp hs))
  · obtain ⟨i, positive, negative⟩ : ∃ i ∈ p.positive, i ∈ p.negative := by
      by_contra! no
      exact apart (Finset.disjoint_left.mpr no)
    have pos : term x p.positive = x i * term x (p.positive.erase i) :=
      (Finset.mul_prod_erase p.positive x positive).symm
    have neg : term (fun v => 1 - x v) p.negative =
        (1 - x i) * term (fun v => 1 - x v) (p.negative.erase i) :=
      (Finset.mul_prod_erase p.negative _ negative).symm
    rw [expand, ite_eq_right apart, map_zero, patternValue, pos, neg]
    rw [mul_mul_mul_comm, opp_pair, zero_mul]

private theorem union_inj (p : Pattern A) (apart : Disjoint p.positive p.negative) :
    Set.InjOn (fun s => p.positive ∪ s) (p.negative.powerset : Set (Finset A)) := by
  intro s hs t ht same
  change p.positive ∪ s = p.positive ∪ t at same
  have left : s ⊆ p.negative := Finset.mem_powerset.mp hs
  have right : t ⊆ p.negative := Finset.mem_powerset.mp ht
  ext i
  constructor
  · intro mem
    have elsewhere : i ∈ p.positive ∪ t := same ▸ Finset.mem_union_right _ mem
    exact (Finset.mem_union.mp elsewhere).resolve_left (fun hp => Finset.disjoint_left.mp apart hp (left mem))
  · intro mem
    have elsewhere : i ∈ p.positive ∪ s := same.symm ▸ Finset.mem_union_right _ mem
    exact (Finset.mem_union.mp elsewhere).resolve_left (fun hp => Finset.disjoint_left.mp apart hp (right mem))

private theorem coeff_if_image (p : Pattern A) (apart : Disjoint p.positive p.negative) (t : Finset A) :
    expand p t = if t ∈ p.negative.powerset.image (fun s => p.positive ∪ s) then 1 else 0 := by
  rw [expand, ite_eq_left apart, Finsupp.finsetSum_apply]
  by_cases present : t ∈ p.negative.powerset.image (fun s => p.positive ∪ s)
  · rw [ite_eq_left present]
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp present
    rw [Finset.sum_eq_single s]
    · simp
    · intro r hr different
      have unionNe : p.positive ∪ r ≠ p.positive ∪ s :=
        fun same => different (union_inj p apart hr hs same)
      simp [unionNe]
    · exact fun absent => (absent hs).elim
  · rw [ite_eq_right present]
    apply Finset.sum_eq_zero
    intro s hs
    have different : p.positive ∪ s ≠ t := fun equality => present (Finset.mem_image.mpr ⟨s, hs, equality⟩)
    simp [different]

theorem support_expand (p : Pattern A) :
    (expand p).support.card = if Disjoint p.positive p.negative then 2 ^ p.negative.card else 0 := by
  by_cases apart : Disjoint p.positive p.negative
  · rw [ite_eq_left apart]
    have supp : (expand p).support = p.negative.powerset.image (fun s => p.positive ∪ s) := by
      ext t
      rw [Finsupp.mem_support_iff, coeff_if_image p apart]
      by_cases has : t ∈ p.negative.powerset.image (fun s => p.positive ∪ s) <;> simp [has]
    rw [supp, Finset.card_image_of_injOn (union_inj p apart), Finset.card_powerset]
  · simp [expand, apart]

theorem coeff_expand (p : Pattern A) (t : Finset A) :
    expand p t = if Disjoint p.positive p.negative ∧ p.positive ⊆ t ∧
      t ⊆ p.positive ∪ p.negative then 1 else 0 := by
  by_cases apart : Disjoint p.positive p.negative
  · rw [coeff_if_image p apart]
    have exactly : t ∈ p.negative.powerset.image (fun s => p.positive ∪ s) ↔
        p.positive ⊆ t ∧ t ⊆ p.positive ∪ p.negative := by
      constructor
      · intro h
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp h
        refine ⟨Finset.subset_union_left, Finset.union_subset Finset.subset_union_left ?_⟩
        exact fun _ h => Finset.mem_union_right _ (Finset.mem_powerset.mp hs h)
      · rintro ⟨inside, cover⟩
        refine Finset.mem_image.mpr ⟨t \ p.positive, Finset.mem_powerset.mpr ?_, ?_⟩
        · intro i hi
          obtain ⟨inT, absent⟩ := Finset.mem_sdiff.mp hi
          exact (Finset.mem_union.mp (cover inT)).resolve_left absent
        · rw [Finset.union_comm, Finset.sdiff_union_of_subset inside]
    simp [exactly, apart]
  · simp [expand, apart]

inductive Factor (A : Type)
  | zero | one | positive (v : A) | negative (v : A)

def factorValue (x : A → F₂) : Factor A → F₂
  | .zero => 0
  | .one => 1
  | .positive v => x v
  | .negative v => 1 - x v

def insertFactor : Factor A → Option (Pattern A) → Option (Pattern A)
  | .zero, _ => none
  | .one, p => p
  | .positive v, some p => some ⟨insert v p.positive, p.negative⟩
  | .negative v, some p => some ⟨p.positive, insert v p.negative⟩
  | _, none => none

def optionValue (x : A → F₂) : Option (Pattern A) → F₂
  | none => 0
  | some p => patternValue x p

private theorem value_insertFactor (x : A → F₂) (f : Factor A) (p : Option (Pattern A)) :
    optionValue x (insertFactor f p) = factorValue x f * optionValue x p := by
  cases f <;> cases p <;> simp [insertFactor, factorValue, optionValue, patternValue, term_insert] <;> ring

def collect (s : List (Factor A)) : Option (Pattern A) :=
  s.foldr insertFactor (some ⟨∅, ∅⟩)

theorem collect_value (x : A → F₂) (s : List (Factor A)) :
    optionValue x (collect s) = (s.map (factorValue x)).prod := by
  induction s with
  | nil => simp [collect, optionValue, patternValue, term]
  | cons head tail ih =>
    change optionValue x (insertFactor head (collect tail)) = factorValue x head * _
    rw [value_insertFactor, ih]
    rfl

end
end BooleanSignedPatterns

#print axioms BooleanSignedPatterns.value_expand
#print axioms BooleanSignedPatterns.support_expand
#print axioms BooleanSignedPatterns.coeff_expand
