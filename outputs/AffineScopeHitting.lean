import AffineBatchProjection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis

/-! A batch lowering the rank of each coordinate scope can be replaced by
    a coordinate hitting set of no larger dimension. -/

namespace AffineScopeHitting

open AffinePivotDefect AffineBatchProjection Module

variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Vector (I : Type) := I → F₂

def coordinate (i : I) : Vector I := Pi.single i 1

def coordSubspace (scope : Finset I) : Submodule F₂ (Vector I) :=
  Submodule.span F₂ ((scope.image coordinate : Finset (Vector I)) : Set (Vector I))

private theorem nonzero_vector_of_ne_bot (H : Submodule F₂ (Vector I)) (notBot : H ≠ ⊥) :
    ∃ x ∈ H, x ≠ (0 : Vector I) := by
  classical
  by_contra fails
  apply notBot
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra ne
  exact fails ⟨x, hx, ne⟩

omit [DecidableEq I] [Fintype I] in
private theorem nonzero_coordinate (x : Vector I) (ne : x ≠ 0) : ∃ i, x i ≠ 0 := by
  classical
  by_contra impossible
  apply ne
  funext i
  by_contra nonzero
  exact impossible ⟨i, nonzero⟩

/-- Every subspace has a coordinate projection with trivial kernel whose
    number of coordinates is at most its rank. -/
theorem determining_coordinates (H : Submodule F₂ (Vector I)) :
    ∃ picked : Finset I, picked.card ≤ finrank F₂ H ∧
      ∀ x ∈ H, (∀ i ∈ picked, x i = 0) → x = 0 := by
  classical
  suffices main : ∀ n (K : Submodule F₂ (Vector I)), finrank F₂ K = n →
      ∃ picked : Finset I, picked.card ≤ n ∧
        ∀ x ∈ K, (∀ i ∈ picked, x i = 0) → x = 0 by
    exact main _ H rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro K dimension
    by_cases empty : K = ⊥
    · exact ⟨∅, by simp, fun x hx _ => by simpa only [empty, Submodule.mem_bot] using hx⟩
    · obtain ⟨v, hv, ne⟩ := nonzero_vector_of_ne_bot K empty
      obtain ⟨i, active⟩ := nonzero_coordinate v ne
      let smaller : Submodule F₂ (Vector I) := K ⊓ LinearMap.ker (LinearMap.proj i)
      have strict : smaller < K := by
        apply lt_of_le_of_ne inf_le_left
        intro equal
        have member : v ∈ smaller := by
          change v ∈ K ⊓ LinearMap.ker (LinearMap.proj i)
          rw [equal]
          exact hv
        exact active (LinearMap.mem_ker.mp member.2)
      have shrinks : finrank F₂ smaller < n :=
        (Submodule.finrank_lt_finrank_of_lt strict).trans_le (Nat.le_of_eq dimension)
      obtain ⟨tail, len, separates⟩ := ih _ shrinks smaller rfl
      refine ⟨insert i tail, ?_, fun x hx values => ?_⟩
      · have bound := Finset.card_insert_le i tail
        omega
      · refine separates x ⟨hx, LinearMap.mem_ker.mpr ?_⟩ (fun j hj => values j (Finset.mem_insert_of_mem hj))
        exact values i (Finset.mem_insert_self i tail)

theorem outside_scope_zero (scope : Finset I) (x : Vector I) (hx : x ∈ coordSubspace scope)
    (j : I) (outside : j ∉ scope) : x j = 0 := by
  have sub : coordSubspace scope ≤ LinearMap.ker (LinearMap.proj j) := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    apply LinearMap.mem_ker.mpr
    change (Pi.single i (1 : F₂) : Vector I) j = 0
    by_cases eq : j = i
    · subst i
      exact False.elim (outside hi)
    · simp [Pi.single_eq_of_ne eq]
  exact LinearMap.mem_ker.mp (sub hx)

theorem coordinate_mem_scope (scope : Finset I) (i : I) (mem : i ∈ scope) :
    coordinate i ∈ coordSubspace scope :=
  Submodule.subset_span (Finset.mem_image_of_mem coordinate mem)

omit [Fintype I] in
theorem coordinate_nonzero (i : I) : coordinate i ≠ (0 : Vector I) := by
  intro zero
  have value := congrFun zero i
  simp [coordinate] at value

theorem coordinate_rank_le (scope : Finset I) : finrank F₂ (coordSubspace scope) ≤ scope.card :=
  (finrank_span_finset_le_card (R := F₂) (scope.image coordinate)).trans Finset.card_image_le

theorem coordinate_rank (scope : Finset I) : finrank F₂ (coordSubspace scope) = scope.card := by
  have forms : coordinate (I := I) = ⇑(Pi.basisFun F₂ I) := by
    funext i
    exact (Pi.basisFun_apply F₂ I i).symm
  have independent : LinearIndependent F₂ (coordinate (I := I)) := by
    rw [forms]
    exact (Pi.basisFun F₂ I).linearIndependent
  have selected : LinearIndependent F₂ (fun i : scope => coordinate i.val) :=
    independent.comp Subtype.val Subtype.val_injective
  have range : Set.range (fun i : scope => coordinate i.val) =
      (scope.image coordinate : Set (Vector I)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image_of_mem _ i.property
    · intro hv
      obtain ⟨i, hi, eq⟩ := Finset.mem_image.mp hv
      exact ⟨⟨i, hi⟩, eq⟩
  have count := finrank_span_eq_card selected
  rw [coordSubspace, ← range]
  exact count.trans (Fintype.card_coe _)

def Hits (picked : Finset I) (scopes : Finset (Finset I)) : Prop :=
  ∀ edge ∈ scopes, ∃ i ∈ picked, i ∈ edge

def Meets (H : Submodule F₂ (Vector I)) (scopes : Finset (Finset I)) : Prop :=
  ∀ edge ∈ scopes, ∃ x ∈ H, x ∈ coordSubspace edge ∧ x ≠ 0

theorem subspace_to_hitting_set (H : Submodule F₂ (Vector I)) (scopes : Finset (Finset I))
    (intersects : Meets H scopes) :
    ∃ picked : Finset I, picked.card ≤ finrank F₂ H ∧ Hits picked scopes := by
  classical
  obtain ⟨picked, rankBound, determines⟩ := determining_coordinates H
  refine ⟨picked, rankBound, fun edge listed => ?_⟩
  obtain ⟨x, hx, inEdge, nonzero⟩ := intersects edge listed
  by_contra missed
  apply nonzero (determines x hx ?_)
  exact fun i hi => outside_scope_zero edge x inEdge i (fun he => missed ⟨i, hi, he⟩)

theorem hitting_set_to_subspace (picked : Finset I) (scopes : Finset (Finset I)) (hits : Hits picked scopes) :
    ∃ H : Submodule F₂ (Vector I), finrank F₂ H ≤ picked.card ∧ Meets H scopes := by
  refine ⟨coordSubspace picked, coordinate_rank_le picked, fun edge listed => ?_⟩
  obtain ⟨i, hp, he⟩ := hits edge listed
  exact ⟨coordinate i, coordinate_mem_scope _ _ hp, coordinate_mem_scope _ _ he, coordinate_nonzero i⟩

private theorem nontrivial_intersection_iff_rank_drop
    (W H : Submodule F₂ (Vector I)) :
    (∃ x ∈ H, x ∈ W ∧ x ≠ 0) ↔ finrank F₂ (W.map H.mkQ) < finrank F₂ W := by
  classical
  have balance := map_rank_balance W H
  constructor
  · rintro ⟨v, hH, hW, nonzero⟩
    have strict : (⊥ : Submodule F₂ (Vector I)) < W ⊓ H := by
      apply lt_of_le_of_ne bot_le
      intro eq
      have inside : v ∈ W ⊓ H := ⟨hW, hH⟩
      exact nonzero (by simpa only [← eq, Submodule.mem_bot] using inside)
    have positive := Submodule.finrank_lt_finrank_of_lt strict
    rw [finrank_bot] at positive
    omega
  · intro rank
    have distinct : (W ⊓ H : Submodule F₂ (Vector I)) ≠ ⊥ := by
      intro eq
      rw [eq, finrank_bot, Nat.add_zero] at balance
      omega
    obtain ⟨x, mem, ne⟩ := nonzero_vector_of_ne_bot (W ⊓ H) distinct
    exact ⟨x, mem.2, mem.1, ne⟩

/-- A rank budget for simultaneous coordinate-scope reduction is exactly
    a size budget for an ordinary hitting set. -/
theorem rank_budget_iff_hitting (scopes : Finset (Finset I)) (k : Nat) :
    (∃ H : Submodule F₂ (Vector I), finrank F₂ H ≤ k ∧ ∀ edge ∈ scopes,
      finrank F₂ ((coordSubspace edge).map H.mkQ) < finrank F₂ (coordSubspace edge)) ↔
        ∃ picked : Finset I, picked.card ≤ k ∧ Hits picked scopes := by
  constructor
  · rintro ⟨H, budget, drops⟩
    have member : Meets H scopes := fun edge found =>
      (nontrivial_intersection_iff_rank_drop _ _).mpr (drops edge found)
    obtain ⟨picked, bound, covers⟩ := subspace_to_hitting_set H scopes member
    exact ⟨picked, bound.trans budget, covers⟩
  · rintro ⟨picked, budget, covers⟩
    obtain ⟨H, bound, member⟩ := hitting_set_to_subspace picked scopes covers
    exact ⟨H, bound.trans budget, fun edge found =>
      (nontrivial_intersection_iff_rank_drop _ _).mp (member edge found)⟩

section EndpointCover

variable {E : Type} [Fintype E] [DecidableEq E]

def paddedEdge (left right : E → I) (e : E) : Finset (I ⊕ E) :=
  {Sum.inl (left e), Sum.inl (right e), Sum.inr e}

omit [Fintype I] [Fintype E] in
theorem paddedEdge_card (left right : E → I) (e : E) (distinct : left e ≠ right e) :
    (paddedEdge left right e).card = 3 := by
  simp [paddedEdge, distinct]

def paddedScopes (left right : E → I) : Finset (Finset (I ⊕ E)) :=
  (Finset.univ : Finset E).image (paddedEdge left right)

omit [Fintype I] in
theorem padded_hitting_iff_endpoint_cover (left right : E → I) (k : Nat) :
    (∃ picked : Finset (I ⊕ E), picked.card ≤ k ∧ Hits picked (paddedScopes left right)) ↔
      ∃ picked : Finset I, picked.card ≤ k ∧ ∀ e, left e ∈ picked ∨ right e ∈ picked := by
  constructor
  · rintro ⟨picked, size, hits⟩
    let eraseTag : I ⊕ E → I := Sum.elim id left
    refine ⟨picked.image eraseTag, Finset.card_image_le.trans size, fun e => ?_⟩
    have listed : paddedEdge left right e ∈ paddedScopes left right :=
      Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
    obtain ⟨v, inPicked, adjacent⟩ := hits _ listed
    simp only [paddedEdge, Finset.mem_insert, Finset.mem_singleton] at adjacent
    rcases adjacent with h | h | h <;> subst v
    · exact Or.inl (Finset.mem_image_of_mem eraseTag inPicked)
    · exact Or.inr (Finset.mem_image_of_mem eraseTag inPicked)
    · exact Or.inl (Finset.mem_image_of_mem eraseTag inPicked)
  · rintro ⟨picked, size, covers⟩
    refine ⟨picked.image Sum.inl, Finset.card_image_le.trans size, fun edge listed => ?_⟩
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp listed
    rcases covers e with l | r
    · exact ⟨Sum.inl (left e), Finset.mem_image_of_mem _ l, by simp [paddedEdge]⟩
    · exact ⟨Sum.inl (right e), Finset.mem_image_of_mem _ r, by simp [paddedEdge]⟩

theorem padded_rank_budget_iff_endpoint_cover (left right : E → I) (k : Nat) :
    (∃ H : Submodule F₂ (Vector (I ⊕ E)), finrank F₂ H ≤ k ∧ ∀ edge ∈ paddedScopes left right,
      finrank F₂ ((coordSubspace edge).map H.mkQ) < finrank F₂ (coordSubspace edge)) ↔
        ∃ picked : Finset I, picked.card ≤ k ∧ ∀ e, left e ∈ picked ∨ right e ∈ picked :=
  (rank_budget_iff_hitting (paddedScopes left right) k).trans (padded_hitting_iff_endpoint_cover left right k)

end EndpointCover

end AffineScopeHitting

#print axioms AffineScopeHitting.determining_coordinates
#print axioms AffineScopeHitting.rank_budget_iff_hitting
#print axioms AffineScopeHitting.padded_rank_budget_iff_endpoint_cover
