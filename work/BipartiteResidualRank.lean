import LinearResidualOrder
import GroupedBooleanSubstitution
import Mathlib.Data.Fintype.Powerset

/-! The exact residual rank of a positive bipartite clause system. -/

namespace BipartiteResidualRank

open AffinePivotDefect (F₂)
open AffineHullBlindCNF (decode)
open BooleanSquarefree LinearResidualOrder
open GroupedBooleanSubstitution (scaled_value)
open Module Submodule Cslib.Logic.PL
open scoped BigOperators

noncomputable section

variable {A B : Type} [Fintype A] [DecidableEq A] [DecidableEq B]

def zeros (x : A → F₂) : Finset A := Finset.univ.filter fun i => x i = 0

def forced (neighbors : A → Finset B) (s : Finset A) : Finset B := s.biUnion neighbors

def table (neighbors : A → Finset B) (x : A → F₂) (y : B → F₂) : F₂ :=
  ∏ i ∈ zeros x, term y (neighbors i)

def unionsOn (neighbors : A → Finset B) (seen : Finset A) : Finset (Finset B) :=
  seen.powerset.image (forced neighbors)

def distinctUnions (neighbors : A → Finset B) : Finset (Finset B) :=
  Finset.univ.image (forced neighbors)

omit [DecidableEq A] in
theorem unionsOn_univ (neighbors : A → Finset B) :
    unionsOn neighbors Finset.univ = distinctUnions neighbors := by
  simp [unionsOn, distinctUnions]

omit [Fintype A] in
private theorem forced_union (neighbors : A → Finset B) (s t : Finset A) :
    forced neighbors (s ∪ t) = forced neighbors s ∪ forced neighbors t := by
  ext b
  simp only [forced, Finset.mem_biUnion, Finset.mem_union]
  constructor
  · rintro ⟨i, in_s | in_t, adjacent⟩
    · exact Or.inl ⟨i, in_s, adjacent⟩
    · exact Or.inr ⟨i, in_t, adjacent⟩
  · rintro (⟨i, in_s, adjacent⟩ | ⟨i, in_t, adjacent⟩)
    · exact ⟨i, Or.inl in_s, adjacent⟩
    · exact ⟨i, Or.inr in_t, adjacent⟩

omit [Fintype A] in
theorem unionsOn_insert (neighbors : A → Finset B) (seen : Finset A) (i : A) :
    unionsOn neighbors (insert i seen) =
      unionsOn neighbors seen ∪ (unionsOn neighbors seen).image (fun t => neighbors i ∪ t) := by
  unfold unionsOn
  rw [Finset.powerset_insert, Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  ext t
  simp only [Finset.mem_image, Function.comp_apply, forced, Finset.biUnion_insert]

omit [Fintype A] in
theorem unionsOn_no_growth_iff (neighbors : A → Finset B) (seen : Finset A) (i : A) :
    unionsOn neighbors (insert i seen) = unionsOn neighbors seen ↔
      neighbors i ∈ unionsOn neighbors seen := by
  rw [unionsOn_insert, Finset.union_eq_left]
  constructor
  · intro fixed
    apply fixed
    refine Finset.mem_image.mpr ⟨∅, ?_, Finset.union_empty _⟩
    exact Finset.mem_image.mpr ⟨∅, by simp, by simp [forced]⟩
  · intro repeated u new
    obtain ⟨v, old, rfl⟩ := Finset.mem_image.mp new
    obtain ⟨s, sSeen, hs⟩ := Finset.mem_image.mp repeated
    obtain ⟨t, tSeen, ht⟩ := Finset.mem_image.mp old
    refine Finset.mem_image.mpr ⟨s ∪ t, ?_, ?_⟩
    · exact Finset.mem_powerset.mpr (Finset.union_subset (Finset.mem_powerset.mp sSeen)
        (Finset.mem_powerset.mp tSeen))
    · rw [forced_union, hs, ht]

omit [Fintype A] in
theorem unionsOn_step_bound (neighbors : A → Finset B) (seen : Finset A) (i : A) :
    (unionsOn neighbors (insert i seen)).card ≤ 2 * (unionsOn neighbors seen).card := by
  rw [unionsOn_insert, two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _)

private theorem product_one_iff {I : Type} (s : Finset I) (f : I → F₂) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  constructor
  · intro all i hi
    rcases AffinePivotDefect.bit_cases (f i) with zero | one
    · rw [Finset.prod_eq_zero hi zero] at all
      exact (zero_ne_one all).elim
    · exact one
  · exact Finset.prod_eq_one

omit [Fintype A] [DecidableEq A] in
private theorem term_union (y : B → F₂) (s t : Finset B) :
    term y (s ∪ t) = term y s * term y t := by
  have equality : term y (s ∪ t) = 1 ↔ term y s * term y t = 1 := by
    have factors : ∀ a b : F₂, a * b = 1 ↔ a = 1 ∧ b = 1 := by decide
    rw [factors]
    simp only [term, product_one_iff, Finset.mem_union]
    exact ⟨fun h => ⟨fun i hi => h i (Or.inl hi), fun i ht => h i (Or.inr ht)⟩,
      fun h i hi => hi.elim (h.1 i) (h.2 i)⟩
  rcases AffinePivotDefect.bit_cases (term y (s ∪ t)) with h | h <;>
    rcases AffinePivotDefect.bit_cases (term y s * term y t) with k | k <;>
    simp [h, k] at equality ⊢

omit [Fintype A] in
private theorem term_forced (neighbors : A → Finset B) (s : Finset A) (y : B → F₂) :
    term y (forced neighbors s) = ∏ i ∈ s, term y (neighbors i) := by
  induction s using Finset.induction_on with
  | empty => simp [forced, term]
  | @insert i earlier fresh ih =>
    rw [forced, Finset.biUnion_insert, term_union, ← forced, ih, Finset.prod_insert fresh]

theorem residual_is_monomial (neighbors : A → Finset B) (x : A → F₂) (y : B → F₂) :
    table neighbors x y = term y (forced neighbors (zeros x)) :=
  (term_forced neighbors (zeros x) y).symm

def nativeCNF (neighbors : A → Finset B) : CNF (A ⊕ B) :=
  (Finset.univ : Finset A).toList.flatMap fun a =>
    (neighbors a).toList.map (fun b => [(.inl a, true), (.inr b, true)])

omit [DecidableEq A] [DecidableEq B] in
theorem native_eval (neighbors : A → Finset B) (x : A → F₂) (y : B → F₂) :
    (nativeCNF neighbors).eval (Sum.elim (decode x) (decode y)) = true ↔ table neighbors x y = 1 := by
  have clauseValue (a : A) (b : B) :
      Clause.eval (Sum.elim (decode x) (decode y)) ([(.inl a, true), (.inr b, true)] : Clause (A ⊕ B)) =
        true ↔ x a = 1 ∨ y b = 1 := by
    simp [Clause.eval, Literal.eval, decode, Bool.or_eq_true]
  simp only [nativeCNF, CNF.eval_flatMap_eq_true_iff, CNF.eval_map_eq_true_iff, Finset.mem_toList,
    Finset.mem_univ, true_implies, clauseValue, table, term, product_one_iff, zeros,
    Finset.mem_filter, true_and]
  constructor
  · intro native a zero b adjacent
    exact (native a b adjacent).resolve_left (by simp [zero])
  · intro tableTrue a b adjacent
    rcases AffinePivotDefect.bit_cases (x a) with zero | one
    · exact Or.inr (tableTrue a zero b adjacent)
    · exact Or.inl one

def monomialEval : NormalForm B →ₗ[F₂] ((B → F₂) → F₂) where
  toFun p y := value y p
  map_add' p q := by funext y; exact map_add (value y) p q
  map_smul' a p := by
    funext y
    exact scaled_value y a p

private theorem eval_injective : Function.Injective (monomialEval (B := B)) :=
  fun _ _ same => ext_of_values (fun y => congrFun same y)

theorem independent_monomials : LinearIndependent F₂ (fun s : Finset B => fun y : B → F₂ => term y s) := by
  have h := (Finsupp.basisSingleOne (ι := Finset B) (R := F₂)).linearIndependent.map'
    monomialEval (LinearMap.ker_eq_bot.mpr eval_injective)
  simpa only [Finsupp.coe_basisSingleOne, Function.comp_def, monomialEval, LinearMap.coe_mk,
    AddHom.coe_mk, value_single, one_mul] using h

private def zeroAt (s : Finset A) (i : A) : F₂ := if i ∈ s then 0 else 1

private theorem zeros_zeroAt (s : Finset A) : zeros (zeroAt s) = s := by
  ext i
  by_cases h : i ∈ s <;> simp [zeros, zeroAt, h]

theorem range_monomials (neighbors : A → Finset B) :
    Set.range (table neighbors) =
      Set.range (fun s : ↥(distinctUnions neighbors) => fun y => term y s.val) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨forced neighbors (zeros x), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩, ?_⟩
    funext y
    exact (residual_is_monomial neighbors x y).symm
  · rintro _ ⟨⟨t, present⟩, rfl⟩
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp present
    refine ⟨zeroAt s, ?_⟩
    funext y
    rw [residual_is_monomial, zeros_zeroAt]

theorem exact_rank (neighbors : A → Finset B) :
    cutRank (table neighbors) = (distinctUnions neighbors).card := by
  unfold cutRank cutSpace
  rw [range_monomials]
  have basis := (independent_monomials (B := B)).comp
    (Subtype.val : ↥(distinctUnions neighbors) → Finset B) Subtype.val_injective
  simpa only [Function.comp_def, Fintype.card_coe] using finrank_span_eq_card basis

def distinctNeighborhoods (neighbors : A → Finset B) : Finset (Finset B) :=
  Finset.univ.image neighbors

omit [DecidableEq A] in
theorem union_count_bound (neighbors : A → Finset B) :
    (distinctUnions neighbors).card ≤ 2 ^ (distinctNeighborhoods neighbors).card := by
  classical
  let D := distinctNeighborhoods neighbors
  have covered : distinctUnions neighbors ⊆ D.powerset.image (fun H => H.biUnion id) := by
    intro t seen
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp seen
    refine Finset.mem_image.mpr ⟨s.image neighbors, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro n present
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp present
      exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩
    · ext b
      simp only [forced, Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · rintro ⟨H, ⟨a, ha, rfl⟩, inside⟩
        exact ⟨a, ha, inside⟩
      · rintro ⟨a, ha, inside⟩
        exact ⟨neighbors a, ⟨a, ha, rfl⟩, inside⟩
  exact (Finset.card_le_card covered).trans (Finset.card_image_le.trans_eq (Finset.card_powerset D))

omit [Fintype A] in
private theorem chain_forced (neighbors : A → Finset B)
    (chain : ∀ a b, neighbors a ⊆ neighbors b ∨ neighbors b ⊆ neighbors a)
    (s : Finset A) : forced neighbors s = ∅ ∨ ∃ a ∈ s, forced neighbors s = neighbors a := by
  induction s using Finset.induction_on with
  | empty => exact Or.inl (by simp [forced])
  | @insert a s fresh ih =>
    have step : forced neighbors (insert a s) = neighbors a ∪ forced neighbors s := by
      simp [forced, Finset.biUnion_insert]
    rcases ih with empty | ⟨b, present, value⟩
    · exact Or.inr ⟨a, Finset.mem_insert_self _ _, by simp [step, empty]⟩
    · rcases chain a b with first | second
      · exact Or.inr ⟨b, Finset.mem_insert_of_mem present, by rw [step, value, Finset.union_eq_right.mpr first]⟩
      · exact Or.inr ⟨a, Finset.mem_insert_self _ _, by rw [step, value, Finset.union_eq_left.mpr second]⟩

theorem chain_rank (neighbors : A → Finset B)
    (chain : ∀ a b, neighbors a ⊆ neighbors b ∨ neighbors b ⊆ neighbors a) :
    cutRank (table neighbors) = (insert ∅ (distinctNeighborhoods neighbors)).card := by
  rw [exact_rank]
  congr 1
  ext t
  constructor
  · intro occurs
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp occurs
    rcases chain_forced neighbors chain s with empty | ⟨a, _, value⟩
    · simp [empty]
    · rw [value]
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩)
  · intro member
    rcases Finset.mem_insert.mp member with rfl | other
    · exact Finset.mem_image.mpr ⟨∅, Finset.mem_univ _, by simp [forced]⟩
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp other
      exact Finset.mem_image.mpr ⟨{a}, Finset.mem_univ _, by simp [forced]⟩

theorem matching_rank :
    cutRank (table (fun i : A => ({i} : Finset A))) = 2 ^ Fintype.card A := by
  rw [exact_rank]
  have all : distinctUnions (fun i : A => ({i} : Finset A)) = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro s
    refine Finset.mem_image.mpr ⟨s, Finset.mem_univ _, ?_⟩
    ext i
    simp [forced]
  rw [all, Finset.card_univ, Fintype.card_finset]

end
end BipartiteResidualRank

#print axioms BipartiteResidualRank.native_eval
#print axioms BipartiteResidualRank.exact_rank
#print axioms BipartiteResidualRank.unionsOn_insert
#print axioms BipartiteResidualRank.unionsOn_no_growth_iff
#print axioms BipartiteResidualRank.unionsOn_step_bound
#print axioms BipartiteResidualRank.union_count_bound
#print axioms BipartiteResidualRank.chain_rank
#print axioms BipartiteResidualRank.matching_rank
