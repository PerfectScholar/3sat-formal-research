import AffineUnionProjection
import AffineVolumeSAT
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Fintype.BigOperators
import CslibFrontier.Logics.Propositional.CNF

/-! Recognize a bounded Boolean relation by its local truth table and normal equations. -/

namespace LocalAffineRecognition

open AffinePivotDefect (F₂ bit_cases)
open AffineUnionProjection AffineVolumeSAT Cslib.Logic.PL Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def Closed (models : Set V) : Prop :=
  ∀ x ∈ models, ∀ y ∈ models, ∀ z ∈ models, x + y - z ∈ models

def directions (models : Set V) (anchor : V) : Submodule F₂ V :=
  Submodule.span F₂ ((fun x => x - anchor) '' models)

def learnedFlat (models : Set V) (anchor : V) : Flat V :=
  ⟨anchor, directions models anchor⟩

theorem inside_hull (models : Set V) (anchor : V) {x : V} (valid : x ∈ models) :
    (learnedFlat models anchor).Has x :=
  Submodule.subset_span ⟨x, valid, rfl⟩

private def closedDirections (models : Set V) (anchor : V) (inside : anchor ∈ models)
    (closed : Closed models) : Submodule F₂ V where
  carrier := {d | anchor + d ∈ models}
  zero_mem' := by simpa using inside
  add_mem' := by
    intro a b ha hb
    change anchor + (a + b) ∈ models
    have h := closed (anchor + a) ha (anchor + b) hb anchor inside
    have same : (anchor + a) + (anchor + b) - anchor = anchor + (a + b) := by abel
    exact same ▸ h
  smul_mem' := by
    intro s d hd
    change anchor + s • d ∈ models
    rcases bit_cases s with h | h
    · simpa [h] using inside
    · simpa [h] using hd

theorem closed_exact (models : Set V) (anchor : V) (inside : anchor ∈ models)
    (closed : Closed models) (x : V) :
    (learnedFlat models anchor).Has x ↔ x ∈ models := by
  let allowed := closedDirections models anchor inside closed
  have hull : directions models anchor ≤ allowed := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, member, rfl⟩
    change anchor + (v - anchor) ∈ models
    simpa using member
  constructor
  · intro fits
    have valid := hull fits
    change anchor + (x - anchor) ∈ models at valid
    simpa using valid
  · exact inside_hull models anchor

theorem exact_iff_closed (models : Set V) (anchor : V) (inside : anchor ∈ models) :
    (∀ x, (learnedFlat models anchor).Has x ↔ x ∈ models) ↔ Closed models := by
  constructor
  · intro exactness a ha b hb c hc
    apply (exactness _).mp
    have h := (learnedFlat models anchor).ternary ((exactness a).mpr ha)
      ((exactness c).mpr hc) ((exactness b).mpr hb)
    have same : a - c + b = a + b - c := by abel
    rwa [same] at h
  · intro closed x
    exact closed_exact models anchor inside closed x

def IsRow (models : Set V) (anchor : V) (observe : Dual F₂ V) : Prop :=
  ∀ x ∈ models, observe x = observe anchor

theorem row_iff_annihilator (models : Set V) (anchor : V) (observe : Dual F₂ V) :
    IsRow models anchor observe ↔ observe ∈ (directions models anchor).dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro valid
    have generated : directions models anchor ≤ LinearMap.ker observe := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v, hv, rfl⟩
      change v - anchor ∈ LinearMap.ker observe
      rw [LinearMap.mem_ker, map_sub, valid v hv, sub_self]
    exact fun _ h => LinearMap.mem_ker.mp (generated h)
  · intro valid x hx
    have vanishes := valid (x - anchor) (Submodule.subset_span ⟨x, hx, rfl⟩)
    simpa only [map_sub, sub_eq_zero] using vanishes

theorem rows_describe_hull (models : Set V) (anchor x : V) :
    (∀ observe : Dual F₂ V, IsRow models anchor observe → observe x = observe anchor) ↔
      (learnedFlat models anchor).Has x := by
  change _ ↔ x - anchor ∈ directions models anchor
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro satisfies φ member
    rw [map_sub, satisfies φ ((row_iff_annihilator models anchor φ).mpr member), sub_self]
  · intro satisfies φ valid
    have vanishes := satisfies φ ((row_iff_annihilator models anchor φ).mp valid)
    simpa only [map_sub, sub_eq_zero] using vanishes

theorem rows_recover_closed (models : Set V) {anchor : V} (inside : anchor ∈ models)
    (closed : Closed models) (x : V) :
    (∀ observe : Dual F₂ V, IsRow models anchor observe → observe x = observe anchor) ↔
      x ∈ models :=
  (rows_describe_hull models anchor x).trans (closed_exact models anchor inside closed x)

theorem flat_reuse_iff (context certificate : Flat V) :
    (∀ x, context.Has x → certificate.Has x) ↔
      certificate.Has context.center ∧ context.direction ≤ certificate.direction := by
  constructor
  · intro permits
    have center := permits context.center context.center_has
    refine ⟨center, fun d hd => ?_⟩
    have along : context.Has (context.center + d) := by
      simpa [Flat.Has] using hd
    have shifted := permits (context.center + d) along
    have diff := certificate.direction.sub_mem shifted center
    have identity : (context.center + d - certificate.center) -
        (context.center - certificate.center) = d := by abel
    rwa [identity] at diff
  · rintro ⟨center, directionsIncluded⟩ x inside
    have sum := certificate.direction.add_mem (directionsIncluded inside) center
    have identity : (x - context.center) + (context.center - certificate.center) =
        x - certificate.center := by abel
    rwa [identity] at sum

theorem strict_refinement [FiniteDimensional F₂ V] (coarse refined : Flat V)
    (nested : ∀ x, refined.Has x → coarse.Has x)
    (lost : ∃ x, coarse.Has x ∧ ¬ refined.Has x) :
    finrank F₂ refined.direction < finrank F₂ coarse.direction := by
  obtain ⟨anchor, included⟩ := (flat_reuse_iff refined coarse).mp nested
  apply Submodule.finrank_lt_finrank_of_lt
  apply lt_of_le_of_ne included
  intro same
  obtain ⟨x, prior, missing⟩ := lost
  apply missing
  change x - refined.center ∈ refined.direction
  rw [same]
  exact (coarse.recenter anchor).mp prior

theorem refinement_steps_bound [FiniteDimensional F₂ V] (state : Nat → Flat V) (steps : Nat)
    (nested : ∀ i < steps, ∀ x, (state (i + 1)).Has x → (state i).Has x)
    (lost : ∀ i < steps, ∃ x, (state i).Has x ∧ ¬ (state (i + 1)).Has x) :
    steps + finrank F₂ (state steps).direction ≤ finrank F₂ (state 0).direction := by
  have below : ∀ j ≤ steps,
      j + finrank F₂ (state j).direction ≤ finrank F₂ (state 0).direction := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro allowed
      have earlier : j < steps := by omega
      have down := strict_refinement (state j) (state (j + 1)) (nested j earlier) (lost j earlier)
      have bound := ih (by omega)
      omega
  exact below steps le_rfl

theorem projected_rows_exact {W : Type} [AddCommGroup W] [Module F₂ W]
    (p : Flat V) (view : V →ₗ[F₂] W) (visible : W) :
    (∀ observe : Dual F₂ W, observe.comp view ∈ p.direction.dualAnnihilator →
      observe visible = observe (view p.center)) ↔ ∃ x, p.Has x ∧ view x = visible := by
  have rows (observe : Dual F₂ W) :
      observe.comp view ∈ p.direction.dualAnnihilator ↔
        observe ∈ (p.direction.map view).dualAnnihilator := by
    simp only [Submodule.mem_dualAnnihilator, LinearMap.comp_apply]
    constructor
    · intro vanishes _ member
      obtain ⟨d, hd, rfl⟩ := Submodule.mem_map.mp member
      exact vanishes d hd
    · intro vanishes d hd
      exact vanishes (view d) (Submodule.mem_map.mpr ⟨d, hd, rfl⟩)
  rw [← Flat.has_map]
  change _ ↔ visible - view p.center ∈ p.direction.map view
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
  constructor
  · intro fits observe member
    rw [map_sub, fits observe ((rows observe).mpr member), sub_self]
  · intro fits observe member
    have value := fits observe ((rows observe).mp member)
    simpa only [map_sub, sub_eq_zero] using value

def table {I : Type} [Fintype I] [DecidableEq I] (f : CNF I) : Finset (I → F₂) :=
  Finset.univ.filter fun x => f.eval (fun i => decide (x i = 1)) = true

theorem table_exact {I : Type} [Fintype I] [DecidableEq I] (f : CNF I) (x : I → F₂) :
    x ∈ table f ↔ f.eval (fun i => decide (x i = 1)) = true := by
  simp [table]

theorem table_bound {I : Type} [Fintype I] [DecidableEq I] (f : CNF I) :
    (table f).card ≤ 2 ^ Fintype.card I := by
  calc
    _ ≤ (Finset.univ : Finset (I → F₂)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = _ := by simp [ZMod.card]

section Coordinate

variable {I : Type} [Fintype I] [DecidableEq I]

def normal (mask : I → F₂) : (I → F₂) →ₗ[F₂] F₂ where
  toFun x := ∑ i, mask i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' a x := by simp [mul_left_comm, Finset.mul_sum]

theorem normal_complete (observe : Dual F₂ (I → F₂)) :
    observe = normal (fun i => observe (Pi.single i 1)) := by
  apply LinearMap.ext
  intro x
  have coordinate : (∑ i : I, (Pi.single i (x i) : I → F₂)) = x := by
    funext j
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  have scale (i : I) :
      (Pi.single i (x i) : I → F₂) = x i • Pi.single i (1 : F₂) := by
    funext j
    by_cases same : j = i <;> simp [same]
  calc
    _ = observe (∑ i : I, Pi.single i (x i)) := congrArg observe coordinate.symm
    _ = _ := by
      rw [map_sum]
      change _ = ∑ i : I, observe (Pi.single i 1) * x i
      apply Finset.sum_congr rfl
      intro i _
      rw [scale, map_smul, smul_eq_mul, mul_comm]

def validNormals (f : CNF I) (anchor : I → F₂) : Finset (I → F₂) :=
  Finset.univ.filter fun mask =>
    ∀ y ∈ table f, normal mask y = normal mask anchor

theorem normals_exact (f : CNF I) (anchor : I → F₂) (inside : anchor ∈ table f)
    (closed : Closed (table f : Set (I → F₂))) (x : I → F₂) :
    (∀ mask ∈ validNormals f anchor, normal mask x = normal mask anchor) ↔
      f.eval (fun i => decide (x i = 1)) = true := by
  rw [← table_exact]
  have useRows := rows_recover_closed (table f : Set (I → F₂)) inside closed x
  constructor
  · intro recognized
    apply useRows.mp
    intro observe known
    rw [normal_complete observe] at known ⊢
    apply recognized
    simp only [validNormals, Finset.mem_filter, Finset.mem_univ, true_and]
    exact known
  · intro actual mask found
    have known : IsRow (table f : Set (I → F₂)) anchor (normal mask) := by
      simpa only [validNormals, Finset.mem_filter, Finset.mem_univ, true_and, IsRow,
        Finset.mem_coe] using found
    exact (useRows.mpr actual) (normal mask) known

theorem candidate_count : (Finset.univ : Finset (I → F₂)).card = 2 ^ Fintype.card I := by
  simp [ZMod.card]

theorem rank_test_exact (f : CNF I) (anchor : I → F₂) (inside : anchor ∈ table f) :
    (table f).card = 2 ^ finrank F₂ (directions (table f : Set (I → F₂)) anchor) ↔
      Closed (table f : Set (I → F₂)) := by
  classical
  let hull := learnedFlat (table f : Set (I → F₂)) anchor
  have inclusive : table f ⊆ points hull := by
    intro x present
    exact (mem_points hull x).mpr (inside_hull _ _ present)
  change (table f).card = 2 ^ finrank F₂ hull.direction ↔ _
  rw [← points_card hull, ← exact_iff_closed _ _ inside]
  constructor
  · intro counts x
    have equality : table f = points hull :=
      Finset.eq_of_subset_of_card_le inclusive (ge_of_eq counts)
    exact (mem_points hull x).symm.trans (by
      change x ∈ points hull ↔ x ∈ table f
      rw [equality])
  · intro exactness
    have equality : table f = points hull := by
      ext x
      exact (exactness x).symm.trans (mem_points hull x).symm
    rw [equality]

end Coordinate

end LocalAffineRecognition

#print axioms LocalAffineRecognition.exact_iff_closed
#print axioms LocalAffineRecognition.rows_recover_closed
#print axioms LocalAffineRecognition.flat_reuse_iff
#print axioms LocalAffineRecognition.refinement_steps_bound
#print axioms LocalAffineRecognition.projected_rows_exact
#print axioms LocalAffineRecognition.table_bound
#print axioms LocalAffineRecognition.normals_exact
#print axioms LocalAffineRecognition.rank_test_exact
