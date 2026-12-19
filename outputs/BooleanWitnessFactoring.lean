import BooleanWitnessAlgebra

/-! The unique squarefree expansion of a conjunction of disjoint disjunctions. -/

namespace BooleanWitnessFactoring

open AffinePivotDefect BooleanWitnessAlgebra Finset
open scoped BigOperators

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]

def block (s : Finset (I × J)) (i : I) : Finset J :=
  (s.filter fun pair => pair.1 = i).image Prod.snd

omit [Fintype I] in
@[simp] theorem mem_block {s : Finset (I × J)} {i : I} {j : J} :
    j ∈ block s i ↔ (i, j) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨i', j'⟩, inside, hj⟩ := mem_image.mp h
    obtain ⟨present, hi⟩ := mem_filter.mp inside
    change i' = i at hi
    change j' = j at hj
    simpa only [hi, hj] using present
  · intro h
    exact mem_image.mpr ⟨(i, j), mem_filter.mpr ⟨h, rfl⟩, rfl⟩

def assemble (parts : I → Finset J) : Finset (I × J) :=
  univ.biUnion fun i => (parts i).image (Prod.mk i)

@[simp] theorem mem_assemble {parts : I → Finset J} {i : I} {j : J} :
    (i, j) ∈ assemble parts ↔ j ∈ parts i := by
  constructor
  · intro h
    obtain ⟨i', _, inside⟩ := mem_biUnion.mp h
    obtain ⟨j', present, same⟩ := mem_image.mp inside
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact present
  · intro h
    exact mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨j, h, rfl⟩⟩

theorem block_assemble (parts : I → Finset J) (i : I) :
    block (assemble parts) i = parts i := by
  ext j
  simp

theorem assemble_blocks (s : Finset (I × J)) :
    assemble (block s) = s := by
  ext ⟨i, j⟩
  simp

def hittingSubsets (x : Finset (I × J)) : Finset (Finset (I × J)) :=
  x.powerset.filter fun s => ∀ i, (block s i).Nonempty

def nonemptySubsets (x : Finset J) : Finset (Finset J) :=
  x.powerset.erase ∅

theorem mem_hittingSubsets {x s : Finset (I × J)} :
    s ∈ hittingSubsets x ↔ s ⊆ x ∧ ∀ i, (block s i).Nonempty := by
  simp [hittingSubsets]

theorem mem_nonemptySubsets {x s : Finset J} :
    s ∈ nonemptySubsets x ↔ s ⊆ x ∧ s.Nonempty := by
  rw [nonemptySubsets, mem_erase, mem_powerset, nonempty_iff_ne_empty, and_comm]

def hittingEquiv (x : Finset (I × J)) :
    ↥(hittingSubsets x) ≃ ∀ i, ↥(nonemptySubsets (block x i)) where
  toFun s i := ⟨block s.val i, mem_nonemptySubsets.mpr
    ⟨fun _ hj => mem_block.mpr ((mem_hittingSubsets.mp s.property).1 (mem_block.mp hj)),
      (mem_hittingSubsets.mp s.property).2 i⟩⟩
  invFun parts := ⟨assemble fun i => (parts i).val, mem_hittingSubsets.mpr
    ⟨fun ⟨i, j⟩ hij => mem_block.mp ((mem_nonemptySubsets.mp (parts i).property).1
        ((mem_assemble (parts := fun k => (parts k).val)).mp hij)),
      fun i => by
        rw [block_assemble]
        exact (mem_nonemptySubsets.mp (parts i).property).2⟩⟩
  left_inv s := Subtype.ext (assemble_blocks s.val)
  right_inv parts := by
    funext i
    exact Subtype.ext (block_assemble (fun j => (parts j).val) i)

theorem card_hittingSubsets (x : Finset (I × J)) :
    (hittingSubsets x).card = ∏ i, (nonemptySubsets (block x i)).card := by
  calc
    _ = Fintype.card ↥(hittingSubsets x) := (Fintype.card_coe _).symm
    _ = Fintype.card (∀ i, ↥(nonemptySubsets (block x i))) :=
      Fintype.card_congr (hittingEquiv x)
    _ = _ := by simp only [Fintype.card_pi, Fintype.card_coe]

theorem card_nonemptySubsets_succ (x : Finset J) :
    (nonemptySubsets x).card + 1 = 2 ^ x.card := by
  rw [nonemptySubsets, card_erase_add_one (mem_powerset.mpr (empty_subset x)), card_powerset]

theorem cast_card_nonemptySubsets (x : Finset J) :
    ((nonemptySubsets x).card : F₂) = if x.Nonempty then 1 else 0 := by
  classical
  by_cases nonempty : x.Nonempty
  · have h := congrArg (fun k : Nat => (k : F₂)) (card_nonemptySubsets_succ x)
    have two : (2 : F₂) = 0 := by decide
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, two,
      zero_pow (Finset.card_ne_zero.mpr nonempty)] at h
    have sum : (1 : F₂) + 1 = 0 := by decide
    rw [ite_eq_left nonempty]
    exact add_right_cancel (h.trans sum.symm)
  · have empty := not_nonempty_iff_eq_empty.mp nonempty
    simp [empty, nonemptySubsets]

def coefficients (s : Finset (I × J)) : F₂ :=
  if ∀ i, (block s i).Nonempty then 1 else 0

def factoredValue (x : Finset (I × J)) : F₂ :=
  ∏ i : I, if (block x i).Nonempty then 1 else 0

theorem evaluate_coefficients (x : Finset (I × J)) :
    evaluate (coefficients (I := I) (J := J)) x = factoredValue x := by
  calc
    _ = ((hittingSubsets x).card : F₂) := by
      simp only [evaluate, coefficients, ← sum_filter, hittingSubsets, sum_const, nsmul_one]
    _ = _ := by
      rw [card_hittingSubsets, Nat.cast_prod, factoredValue]
      simp_rw [cast_card_nonemptySubsets]

def writtenSupports [Fintype J] (p : Coefficients (I × J)) : Finset (Finset (I × J)) :=
  univ.filter fun s => p s ≠ 0

theorem exact_support_count [Fintype J] (p : Coefficients (I × J))
    (same : ∀ x, evaluate p x = factoredValue x) :
    (writtenSupports p).card = (2 ^ Fintype.card J - 1) ^ Fintype.card I := by
  have unique : p = coefficients := by
    apply evaluate_injective
    funext x
    exact (same x).trans (evaluate_coefficients x).symm
  have supports : writtenSupports p = hittingSubsets univ := by
    ext s
    simp only [unique, writtenSupports, mem_filter, mem_hittingSubsets, subset_univ, mem_univ,
      true_and, coefficients]
    split <;> simp_all
  rw [supports, card_hittingSubsets]
  have blockUniv (i : I) : block (univ : Finset (I × J)) i = univ := by ext; simp
  simp only [blockUniv]
  have localCard := card_nonemptySubsets_succ (univ : Finset J)
  simp only [card_univ] at localCard
  have count : (nonemptySubsets (univ : Finset J)).card = 2 ^ Fintype.card J - 1 := by omega
  simp only [count, prod_const, card_univ]

theorem paired_support_count (n : Nat) (p : Coefficients (Fin n × Bool))
    (same : ∀ x, evaluate p x = factoredValue x) :
    (writtenSupports p).card = 3 ^ n := by
  simpa using exact_support_count p same

end BooleanWitnessFactoring

#print axioms BooleanWitnessFactoring.hittingEquiv
#print axioms BooleanWitnessFactoring.evaluate_coefficients
#print axioms BooleanWitnessFactoring.exact_support_count
#print axioms BooleanWitnessFactoring.paired_support_count
