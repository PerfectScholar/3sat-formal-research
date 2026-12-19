import AffineUnionVolume

/-! The signed intersection recurrence has a genuine exponential family:
    independent coordinate hyperplanes leave no opportunities for cancellation. -/

namespace AffineUnionIntersectionLower

open AffineUnionVolume

variable {α : Type} [DecidableEq α]

theorem coefficient_preserved (piece key : Finset α) (state : Coefficients α)
    (outside : ¬ key ⊆ piece) : addPiece piece state key = state key := by
  have mapOutside : key ∉ (state.mapDomain (piece ∩ ·)).support := by
    intro active
    obtain ⟨t, _, eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support active)
    apply outside
    rw [← eq]
    exact Finset.inter_subset_left
  have different : piece ≠ key := by
    intro eq
    subst key
    exact outside (Finset.Subset.refl _)
  simp [addPiece, Ne.symm different, Finsupp.notMem_support_iff.mp mapOutside]

theorem outside_keys_survive (front tail : List (Finset α)) (key : Finset α)
    (outside : ∀ p ∈ front, ¬ key ⊆ p) :
    collect (front ++ tail) key = collect tail key := by
  induction front with
  | nil => rfl
  | cons p rest ih =>
      change addPiece p (collect (rest ++ tail)) key = collect tail key
      rw [coefficient_preserved _ _ _ (outside p List.mem_cons_self)]
      exact ih (fun r hr => outside r (List.mem_cons_of_mem _ hr))

theorem support_card_doubles (piece : Finset α) (state : Coefficients α)
    (fresh : piece ∉ state.support)
    (freshMeet : piece ∉ state.support.image (piece ∩ ·))
    (meetInjective : Set.InjOn (piece ∩ ·) state.support)
    (oldVsNew : Disjoint state.support (state.support.image (piece ∩ ·))) :
    (addPiece piece state).support.card = 2 * state.support.card + 1 := by
  have justOne : (Finsupp.single piece (1 : ℤ)).support = {piece} :=
    Finsupp.support_single _ (by decide)
  have oldSingle : Disjoint state.support (Finsupp.single piece (1 : ℤ)).support := by
    rw [justOne]
    exact Finset.disjoint_left.mpr (fun _ old single => fresh (Finset.mem_singleton.mp single ▸ old))
  have singleVsNew : Disjoint ({piece} : Finset (Finset α)) (state.support.image (piece ∩ ·)) :=
    Finset.disjoint_left.mpr (fun _ s new => freshMeet (Finset.mem_singleton.mp s ▸ new))
  have left := Finsupp.support_add_eq oldSingle
  rw [justOne] at left
  have right : (-(state.mapDomain (piece ∩ ·))).support = state.support.image (piece ∩ ·) := by
    rw [Finsupp.support_neg, Finsupp.mapDomain_support_of_injOn _ meetInjective]
  have separate : Disjoint (state + Finsupp.single piece (1 : ℤ)).support
      (-(state.mapDomain (piece ∩ ·))).support := by
    rw [left, right]
    exact Finset.disjoint_union_left.mpr ⟨oldVsNew, singleVsNew⟩
  have imageSize : (state.support.image (piece ∩ ·)).card = state.support.card :=
    Finset.card_image_of_injOn meetInjective
  have singletonSeparate : Disjoint state.support ({piece} : Finset (Finset α)) := justOne ▸ oldSingle
  rw [addPiece, sub_eq_add_neg, Finsupp.support_add_eq separate, Finset.card_union_of_disjoint separate,
    left, right, Finset.card_union_of_disjoint singletonSeparate, Finset.card_singleton, imageSize]
  omega

variable {I : Type} [DecidableEq I] [Fintype I]

def zeroSpace (s : Finset I) : Finset (I → Bool) :=
  Finset.univ.filter (fun x => ∀ i ∈ s, x i = false)

def hyperplane (i : I) : Finset (I → Bool) := zeroSpace {i}

theorem zeroSpace_injective : Function.Injective (zeroSpace (I := I)) := by
  have included (s t : Finset I) (same : zeroSpace s = zeroSpace t) : s ⊆ t := by
    intro i hi
    by_contra outside
    let x : I → Bool := fun j => decide (j = i)
    have fits : x ∈ zeroSpace t := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j hj => ?_⟩
      have different : j ≠ i := fun eq => outside (eq ▸ hj)
      simp [x, different]
    rw [← same] at fits
    have impossible := (Finset.mem_filter.mp fits).2 i hi
    simp [x] at impossible
  exact fun a b same => Finset.Subset.antisymm (included a b same) (included b a same.symm)

theorem hyperplane_meet (i : I) (s : Finset I) :
    hyperplane i ∩ zeroSpace s = zeroSpace (insert i s) := by
  ext x
  simp [hyperplane, zeroSpace]

private theorem generated_hyperplanes (xs : List I) {t : Finset (I → Bool)}
    (ht : t ∈ generated (xs.map hyperplane)) :
    ∃ s : Finset I, s ⊆ xs.toFinset ∧ s.Nonempty ∧ t = zeroSpace s := by
  induction xs generalizing t with
  | nil => simp [generated] at ht
  | cons i xs prior =>
      change t ∈ insert (hyperplane i) (generated (xs.map hyperplane) ∪
        (generated (xs.map hyperplane)).image (hyperplane i ∩ ·)) at ht
      rcases Finset.mem_insert.mp ht with rfl | others
      · exact ⟨{i}, by simp, by simp, rfl⟩
      rcases Finset.mem_union.mp others with old | met
      · obtain ⟨s, inside, ne, eq⟩ := prior old
        exact ⟨s, inside.trans (by simp), ne, eq⟩
      · obtain ⟨previous, hp, rfl⟩ := Finset.mem_image.mp met
        obtain ⟨s, hs, _, eq⟩ := prior hp
        refine ⟨insert i s, ?_, by simp, by rw [eq, hyperplane_meet]⟩
        simp only [List.toFinset_cons]
        exact Finset.insert_subset_insert i hs

/-- For any ordering of distinct coordinate hyperplanes, every one of the
    2^m-1 nonempty selections contributes its own nonzero state entry. -/
theorem independent_hyperplanes_size (xs : List I) (distinct : xs.Nodup) :
    (collect (xs.map hyperplane)).support.card = 2 ^ xs.length - 1 := by
  induction xs with
  | nil => simp [collect]
  | cons i tail prior =>
      obtain ⟨outside, rest⟩ := List.nodup_cons.mp distinct
      let state := collect (tail.map hyperplane)
      have shape (t : Finset (I → Bool)) (ht : t ∈ state.support) :
          ∃ s : Finset I, i ∉ s ∧ s.Nonempty ∧ t = zeroSpace s := by
        obtain ⟨s, included, ne, eq⟩ := generated_hyperplanes tail (support_subset_generated _ ht)
        exact ⟨s, fun hi => outside (List.mem_toFinset.mp (included hi)), ne, eq⟩
      have fresh : hyperplane i ∉ state.support := by
        intro bad
        obtain ⟨s, missing, _, eq⟩ := shape _ bad
        have same : ({i} : Finset I) = s := zeroSpace_injective eq
        exact missing (same ▸ Finset.mem_singleton_self i)
      have freshMeet : hyperplane i ∉ state.support.image (hyperplane i ∩ ·) := by
        intro bad
        obtain ⟨t, ht, eq⟩ := Finset.mem_image.mp bad
        obtain ⟨s, missing, ⟨j, hj⟩, rfl⟩ := shape t ht
        rw [hyperplane_meet] at eq
        have same : insert i s = {i} := zeroSpace_injective eq
        have jIsI : j = i := Finset.mem_singleton.mp (same ▸ Finset.mem_insert_of_mem hj)
        exact missing (jIsI ▸ hj)
      have injective : Set.InjOn (hyperplane i ∩ ·) state.support := by
        intro a ha b hb eq
        obtain ⟨s, hs, _, rfl⟩ := shape a ha
        obtain ⟨t, ht, _, rfl⟩ := shape b hb
        change hyperplane i ∩ zeroSpace s = hyperplane i ∩ zeroSpace t at eq
        rw [hyperplane_meet, hyperplane_meet] at eq
        have same : insert i s = insert i t := zeroSpace_injective eq
        have erased := congrArg (fun u : Finset I => u.erase i) same
        rw [Finset.erase_insert hs, Finset.erase_insert ht] at erased
        rw [erased]
      have separate : Disjoint state.support (state.support.image (hyperplane i ∩ ·)) := by
        apply Finset.disjoint_left.mpr
        intro t ht both
        obtain ⟨s, missing, _, rfl⟩ := shape t ht
        obtain ⟨r, hr, eq⟩ := Finset.mem_image.mp both
        obtain ⟨u, _, _, rfl⟩ := shape r hr
        rw [hyperplane_meet] at eq
        have same : insert i u = s := zeroSpace_injective eq
        exact missing (same ▸ Finset.mem_insert_self _ _)
      change (addPiece (hyperplane i) state).support.card = 2 ^ (tail.length + 1) - 1
      rw [support_card_doubles _ _ fresh freshMeet injective separate]
      have tailSize : state.support.card = 2 ^ tail.length - 1 := prior rest
      rw [tailSize, pow_succ]
      have positive : 0 < 2 ^ tail.length := by positivity
      omega

end AffineUnionIntersectionLower

#print axioms AffineUnionIntersectionLower.support_card_doubles
#print axioms AffineUnionIntersectionLower.outside_keys_survive
#print axioms AffineUnionIntersectionLower.independent_hyperplanes_size
