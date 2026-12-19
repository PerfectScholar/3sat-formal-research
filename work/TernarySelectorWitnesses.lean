import TernarySelectorHull
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Exact progress queries and a bound on original witnesses for a lifted hull. -/

namespace TernarySelectorWitnesses

open AffinePivotDefect (F₂)
open AffineSubspace GuardedParityHull Module TernarySelectorHull
open AffineHullPropagation (budget budget_strict)
open scoped BigOperators

variable {V C : Type}

def hull (lits : Literals V C) (sample : Set (Bits V)) : AffineSubspace F₂ (Point V C) :=
  affineSpan F₂ (liftedOver lits sample)

def Query (lits : Literals V C) (sample : Set (Bits V)) (x : Bits V) : Prop :=
  x ∈ original lits ∧ (x ∉ affineSpan F₂ sample ∨
    ∃ c i j, IsolatedOn lits sample c i ∧ j ≠ i ∧ lits c i x = 1 ∧ lits c j x = 1)

theorem query_empty_iff (lits : Literals V C) (x : Bits V) :
    Query lits ∅ x ↔ x ∈ original lits := by
  exact ⟨And.left, fun valid => ⟨valid, Or.inl (by
    rw [AffineSubspace.span_empty]
    exact Set.notMem_empty x)⟩⟩

theorem hull_mono (lits : Literals V C) : Monotone (hull lits) :=
  fun _ _ nested => affineSpan_mono F₂ fun _ p => ⟨p.1, nested p.2⟩

@[simp] theorem hull_original (lits : Literals V C) :
    hull lits (original lits) = affineSpan F₂ (lifted lits) := by
  simp [hull]

variable [Fintype C] [DecidableEq C]

theorem query_iff_outside_fiber (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) (x : Bits V) :
    Query lits sample x ↔
      ∃ s : Selectors C, (x, s) ∈ lifted lits ∧ (x, s) ∉ hull lits sample := by
  classical
  constructor
  · rintro ⟨source, outside | ⟨c, i, j, alone, different, yesI, yesJ⟩⟩
    · obtain ⟨s, hs⟩ := (projection_iff lits x).mpr source
      exact ⟨s, hs, fun h => outside (necessaryOn lits h).1⟩
    · obtain ⟨s, hs, zero⟩ := coactivation_witness lits source c i j different yesJ
      refine ⟨s, hs, fun h => ?_⟩
      have contradiction := (necessaryOn lits h).2.2 c i alone
      change s c i = lits c i x at contradiction
      simp [zero, yesI] at contradiction
  · rintro ⟨s, model, outside⟩
    refine ⟨(projection_iff lits x).mp ⟨s, model⟩, ?_⟩
    by_contra none
    apply outside
    apply (mem_sample_hull_iff lits valid (x, s)).mpr
    refine ⟨by
      by_contra h
      exact none (Or.inl h), model.1, ?_⟩
    intro c i alone
    have onPoint : IsolatedOn lits ({x} : Set (Bits V)) c i := by
      intro y hy j different yesI yesJ
      have same : y = x := hy
      subst y
      exact none (Or.inr ⟨c, i, j, alone, different, yesI, yesJ⟩)
    exact isolated_value_on lits (sample := {x}) model rfl onPoint

theorem query_iff_growth (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) {x : Bits V} :
    Query lits sample x ↔ hull lits sample < hull lits (insert x sample) := by
  classical
  constructor
  · intro useful
    obtain ⟨s, hs, outside⟩ := (query_iff_outside_fiber lits valid x).mp useful
    have inside : (x, s) ∈ hull lits (insert x sample) :=
      subset_affineSpan _ _ ⟨hs, Set.mem_insert x sample⟩
    apply lt_of_le_of_ne (hull_mono lits (Set.subset_insert x sample))
    intro equal
    exact outside (equal.symm ▸ inside)
  · intro grows
    by_contra none
    apply (not_le_of_gt grows)
    apply affineSpan_le.mpr
    rintro ⟨y, s⟩ ⟨model, included⟩
    rcases Set.mem_insert_iff.mp included with same | known
    · change y = x at same
      subst y
      by_contra outside
      exact none ((query_iff_outside_fiber lits valid x).mpr ⟨s, model, outside⟩)
    · exact subset_affineSpan _ _ ⟨model, known⟩

theorem complete_iff (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) :
    hull lits sample = hull lits (original lits) ↔ ∀ x, ¬ Query lits sample x := by
  classical
  constructor
  · intro equal x useful
    obtain ⟨s, holds, outside⟩ := (query_iff_outside_fiber lits valid x).mp useful
    have inside : (x, s) ∈ hull lits (original lits) :=
      subset_affineSpan _ _ ⟨holds, useful.1⟩
    exact outside (equal.symm ▸ inside)
  · intro done
    apply le_antisymm (hull_mono lits valid)
    apply affineSpan_le.mpr
    rintro ⟨x, s⟩ ⟨holds, _⟩
    by_contra outside
    exact done x ((query_iff_outside_fiber lits valid x).mpr ⟨s, holds, outside⟩)

def sampleSet (points : List (Bits V)) : Set (Bits V) := {x | x ∈ points}

structure Oracle (lits : Literals V C) where
  ask : List (Bits V) → Option (Bits V)
  some_correct : ∀ points x, ask points = some x → Query lits (sampleSet points) x
  none_correct : ∀ points, ask points = none → ∀ x, ¬ Query lits (sampleSet points) x

def collect (ask : List (Bits V) → Option (Bits V)) :
    Nat → List (Bits V) → List (Bits V)
  | 0, points => points
  | fuel + 1, points =>
    match ask points with
    | none => points
    | some x => collect ask fuel (x :: points)

@[simp] theorem sampleSet_empty : sampleSet ([] : List (Bits V)) = ∅ := by
  ext x
  simp [sampleSet]

@[simp] theorem sampleSet_cons (x : Bits V) (points : List (Bits V)) :
    sampleSet (x :: points) = insert x (sampleSet points) := by
  ext y
  simp [sampleSet]

theorem length_collect (ask : List (Bits V) → Option (Bits V)) (fuel : Nat)
    (points : List (Bits V)) : (collect ask fuel points).length ≤ points.length + fuel := by
  induction fuel generalizing points with
  | zero => simp [collect]
  | succ fuel ih =>
    cases reply : ask points with
    | none => simp [collect, reply]
    | some x =>
      simp only [collect, reply]
      have next := ih (x :: points)
      simp only [List.length_cons] at next
      omega

omit [Fintype C] [DecidableEq C] in
theorem collect_valid {lits : Literals V C} (oracle : Oracle lits) (fuel : Nat)
    (points : List (Bits V)) (valid : sampleSet points ⊆ original lits) :
    sampleSet (collect oracle.ask fuel points) ⊆ original lits := by
  induction fuel generalizing points with
  | zero => exact valid
  | succ fuel ih =>
    cases reply : oracle.ask points with
    | none => simpa [collect, reply] using valid
    | some x =>
      have source := (oracle.some_correct points x reply).1
      have enlarged : sampleSet (x :: points) ⊆ original lits := by
        rw [sampleSet_cons]
        exact Set.insert_subset_iff.mpr ⟨source, valid⟩
      simpa [collect, reply] using ih _ enlarged

variable [Fintype V]

omit [DecidableEq C] in
private theorem budget_mono {a b : AffineSubspace F₂ (Point V C)} (le : a ≤ b) :
    budget a ≤ budget b := by
  rcases lt_or_eq_of_le le with lt | equal
  · exact (budget_strict lt).le
  · simp [equal]

theorem collect_complete_at {lits : Literals V C} (oracle : Oracle lits)
    (fuel : Nat) (points : List (Bits V)) (valid : sampleSet points ⊆ original lits)
    (enough : budget (hull lits (original lits)) ≤ budget (hull lits (sampleSet points)) + fuel) :
    hull lits (sampleSet (collect oracle.ask fuel points)) = hull lits (original lits) := by
  induction fuel generalizing points with
  | zero =>
    apply (complete_iff lits valid).mpr
    intro x useful
    have grows := budget_strict ((query_iff_growth lits valid).mp useful)
    have bounded : budget (hull lits (insert x (sampleSet points))) ≤
        budget (hull lits (original lits)) :=
      budget_mono (hull_mono lits (Set.insert_subset_iff.mpr ⟨useful.1, valid⟩))
    omega
  | succ fuel ih =>
    cases reply : oracle.ask points with
    | none => simpa [collect, reply] using (complete_iff lits valid).mpr (oracle.none_correct points reply)
    | some x =>
      have useful := oracle.some_correct points x reply
      have enlarged : sampleSet (x :: points) ⊆ original lits := by
        rw [sampleSet_cons]
        exact Set.insert_subset_iff.mpr ⟨useful.1, valid⟩
      have grows : budget (hull lits (sampleSet points)) < budget (hull lits (sampleSet (x :: points))) := by
        rw [sampleSet_cons]
        exact budget_strict ((query_iff_growth lits valid).mp useful)
      simpa [collect, reply] using ih _ enlarged (by omega)

private def rowSum : Point V C →ₗ[F₂] (C → F₂) where
  toFun a c := ∑ i, a.2 c i
  map_add' _ _ := by
    funext c
    exact Finset.sum_add_distrib
  map_smul' k a := by
    funext c
    change (∑ i, k • a.2 c i) = k • ∑ i, a.2 c i
    rw [Finset.smul_sum]

omit [Fintype C] [DecidableEq C] [Fintype V] in
private theorem rowSum_surjective : Function.Surjective (rowSum (V := V) (C := C)) := by
  intro rhs
  refine ⟨(0, fun c => Pi.single (0 : Fin 3) (rhs c)), ?_⟩
  funext c
  change ∑ i, (Pi.single (0 : Fin 3) (rhs c) : Fin 3 → F₂) i = rhs c
  simp [Pi.single_apply]

omit [Fintype C] [DecidableEq C] [Fintype V] in
private theorem direction_le_rowSum_ker :
    (parityContext V C (Fin 3)).direction ≤ (rowSum (V := V) (C := C)).ker := by
  intro a direction
  let base : Point V C := (0, oneHot (fun _ : C => 0))
  have baseIn : base ∈ parityContext V C (Fin 3) := oneHot_in_context _ _
  have shifted := vadd_mem_of_mem_direction direction baseIn
  rw [LinearMap.mem_ker]
  funext c
  have baseRow : ∑ i, base.2 c i = 1 := baseIn c
  have total : ∑ i, (a.2 c i + base.2 c i) = 1 := shifted c
  rw [Finset.sum_add_distrib, baseRow, ← zero_add (1 : F₂)] at total
  exact add_right_cancel total

omit [DecidableEq C] in
theorem parity_direction_bound :
    finrank F₂ (parityContext V C (Fin 3)).direction ≤ Fintype.card V + 2 * Fintype.card C := by
  have rangeTop := LinearMap.range_eq_top.mpr (rowSum_surjective (V := V) (C := C))
  have balance := (rowSum (V := V) (C := C)).finrank_range_add_finrank_ker
  have ambient : finrank F₂ (Point V C) = Fintype.card V + 3 * Fintype.card C := by
    change finrank F₂ (Bits V × Selectors C) = _
    rw [Module.finrank_prod, Module.finrank_pi]
    change Fintype.card V + finrank F₂ (C → Fin 3 → F₂) = _
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  have kernelBalance : Fintype.card C + finrank F₂ (rowSum (V := V) (C := C)).ker =
      Fintype.card V + 3 * Fintype.card C := by
    have dimRange : finrank F₂ (rowSum (V := V) (C := C)).range = Fintype.card C := by
      rw [rangeTop, finrank_top, Module.finrank_pi]
    calc
      _ = finrank F₂ (rowSum (V := V) (C := C)).range +
          finrank F₂ (rowSum (V := V) (C := C)).ker := by rw [dimRange]
      _ = finrank F₂ (Point V C) := balance
      _ = _ := ambient
  have split : Fintype.card V + 3 * Fintype.card C =
      Fintype.card C + (Fintype.card V + 2 * Fintype.card C) := by omega
  have exactKernel := Nat.add_left_cancel (kernelBalance.trans split)
  exact (Submodule.finrank_mono (direction_le_rowSum_ker (V := V) (C := C))).trans_eq exactKernel

omit [DecidableEq C] in
theorem full_budget_bound (lits : Literals V C) :
    budget (hull lits (original lits)) ≤ Fintype.card V + 2 * Fintype.card C + 1 := by
  classical
  have inside : hull lits (original lits) ≤ parityContext V C (Fin 3) :=
    affineSpan_le.mpr fun _ h => h.1.1
  have d := Submodule.finrank_mono (direction_le inside)
  have h := parity_direction_bound (V := V) (C := C)
  unfold budget
  split <;> omega

theorem collect_complete {lits : Literals V C} (oracle : Oracle lits) :
    hull lits (sampleSet (collect oracle.ask (Fintype.card V + 2 * Fintype.card C + 1) [])) =
      affineSpan F₂ (lifted lits) := by
  rw [← hull_original]
  apply collect_complete_at oracle _ [] (by simp)
  exact (full_budget_bound lits).trans (Nat.le_add_left _ _)

noncomputable def classicalOracle (lits : Literals V C) : Oracle lits := by
  classical
  refine ⟨fun points => if found : ∃ x, Query lits (sampleSet points) x
    then some (Classical.choose found) else none, ?_, ?_⟩
  · intro points x
    split
    · intro eq
      have hx := Classical.choose_spec ‹∃ x, Query lits (sampleSet points) x›
      simpa [Option.some.inj eq] using hx
    · simp
  · intro points
    split
    · simp
    · exact fun _ x hx => ‹¬ ∃ x, Query lits (sampleSet points) x› ⟨x, hx⟩

theorem exists_small_witness_set (lits : Literals V C) :
    ∃ points : List (Bits V), sampleSet points ⊆ original lits ∧
      points.length ≤ Fintype.card V + 2 * Fintype.card C + 1 ∧
      hull lits (sampleSet points) = affineSpan F₂ (lifted lits) := by
  let oracle := classicalOracle lits
  let fuel := Fintype.card V + 2 * Fintype.card C + 1
  refine ⟨collect oracle.ask fuel [], collect_valid oracle fuel [] (by simp), ?_, collect_complete oracle⟩
  simpa using length_collect oracle.ask fuel []

end TernarySelectorWitnesses

#print axioms TernarySelectorWitnesses.query_iff_outside_fiber
#print axioms TernarySelectorWitnesses.query_iff_growth
#print axioms TernarySelectorWitnesses.collect_complete
#print axioms TernarySelectorWitnesses.exists_small_witness_set
