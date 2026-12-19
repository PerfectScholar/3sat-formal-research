import AffineHullPropagation

/-! Affine information in groups of guards, conditioned on all odd parity rows. -/

namespace GuardedParityHull

open AffinePivotDefect (F₂)
open AffineSubspace Finset
open scoped BigOperators

abbrev Assignment (V C I : Type) := (V → F₂) × (C → I → F₂)
abbrev Guard (V C I : Type) := C → I → (V → F₂) → Prop

variable {V C I : Type} [Fintype I] [DecidableEq I]

def parityContext (V C I : Type) [Fintype I] : AffineSubspace F₂ (Assignment V C I) where
  carrier := {a | ∀ c, ∑ i, a.2 c i = 1}
  smul_vsub_vadd_mem' := by
    intro t a b d ha hb hd c
    change (∑ i, (t * (a.2 c i - b.2 c i) + d.2 c i)) = 1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [ha c, hb c, hd c]
    simp

def Compatible (guard : Guard V C I) (checked : C → I → Prop) (a : Assignment V C I) : Prop :=
  ∀ c i, checked c i → a.2 c i = 1 → guard c i a.1

def models (guard : Guard V C I) (checked : C → I → Prop) : Set (Assignment V C I) :=
  {a | a ∈ parityContext V C I ∧ Compatible guard checked a}

def oneHot (slot : C → I) : C → I → F₂ :=
  fun c => Pi.single (slot c) 1

theorem oneHot_in_context (x : V → F₂) (slot : C → I) :
    (x, oneHot slot) ∈ parityContext V C I := by
  intro c
  simp [oneHot, Pi.single_apply]

theorem oneHot_models (guard : Guard V C I) (checked : C → I → Prop)
    (x : V → F₂) (slot : C → I) (respects : ∀ c, checked c (slot c) → guard c (slot c) x) :
    (x, oneHot slot) ∈ models guard checked := by
  refine ⟨oneHot_in_context x slot, ?_⟩
  intro c i selected active
  by_cases same : i = slot c
  · subst i
    exact respects c selected
  · simp [oneHot, same] at active

theorem projection_iff (guard : Guard V C I) (checked : C → I → Prop) (x : V → F₂) :
    (∃ s : C → I → F₂, (x, s) ∈ models guard checked) ↔
      ∀ c, ∃ i, ¬checked c i ∨ guard c i x := by
  classical
  constructor
  · rintro ⟨s, odd, respects⟩ c
    have hasActive : ∃ i, s c i = 1 := by
      by_contra! none
      have zeros (i : I) : s c i = 0 := by
        rcases AffinePivotDefect.bit_cases (s c i) with h | h
        · exact h
        · exact (none i h).elim
      have summation : ∑ i, s c i = (1 : F₂) := odd c
      simp [zeros] at summation
    obtain ⟨i, active⟩ := hasActive
    refine ⟨i, ?_⟩
    by_cases selected : checked c i
    · exact Or.inr (respects c i selected active)
    · exact Or.inl selected
  · intro possible
    choose slot available using possible
    refine ⟨oneHot slot, oneHot_models guard checked x slot ?_⟩
    intro c selected
    exact (available c).resolve_left (fun missing => missing selected)

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

private def originalDirection (v : V) : Assignment V C I :=
  (Pi.single v 1, 0)

private def selectorDirection (hole : C → I) (c : C) (i : I) : Assignment V C I :=
  (0, Pi.single c (Pi.single i 1 - Pi.single (hole c) 1))

omit [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] in
private theorem row_expansion (u : I → F₂) (p k : I) (zeroSum : ∑ i, u i = 0) :
    (∑ i, u i * ((Pi.single i 1 : I → F₂) k - (Pi.single p 1 : I → F₂) k)) = u k := by
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, zeroSum, zero_mul, sub_zero]
  simp [Pi.single_apply]

omit [Fintype V] [DecidableEq V] in
private theorem sum_selector_directions (hole : C → I) (d : Assignment V C I)
    (zeroSum : ∀ c, ∑ i, d.2 c i = 0) :
    (∑ c, ∑ i, d.2 c i • selectorDirection (V := V) hole c i) = (0, d.2) := by
  apply Prod.ext
  · change (LinearMap.fst F₂ (V → F₂) (C → I → F₂)) _ = 0
    simp [map_sum, selectorDirection]
  · funext c k
    change (LinearMap.snd F₂ (V → F₂) (C → I → F₂) _) c k = d.2 c k
    simp only [map_sum, map_smul, LinearMap.snd_apply, selectorDirection, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    rw [Finset.sum_eq_single c]
    · simp only [ite_true]
      exact row_expansion (d.2 c) (hole c) k (zeroSum c)
    · intro j _ ne
      simp [Ne.symm ne]
    · simp

omit [Fintype I] [DecidableEq I] [Fintype C] [DecidableEq C] in
private theorem sum_original_directions (d : Assignment V C I) :
    (∑ v, d.1 v • originalDirection (C := C) (I := I) v) = (d.1, 0) := by
  apply Prod.ext
  · funext v
    change (LinearMap.fst F₂ (V → F₂) (C → I → F₂) _) v = d.1 v
    simp [map_sum, Finset.sum_apply, originalDirection, Pi.single_apply]
  · change (LinearMap.snd F₂ (V → F₂) (C → I → F₂)) _ = 0
    simp [map_sum, originalDirection]

theorem hull_eq_context (guard : Guard V C I) (checked : C → I → Prop)
    (inhabitedGuard : ∀ c i, ∃ x, guard c i x)
    (hole : C → I) (missing : ∀ c, ¬checked c (hole c)) :
    affineSpan F₂ (models guard checked) = parityContext V C I := by
  let hull := affineSpan F₂ (models guard checked)
  have anchor_mem (x : V → F₂) : (x, oneHot hole) ∈ hull :=
    subset_affineSpan F₂ _ (oneHot_models guard checked x hole (fun c h => (missing c h).elim))
  have orig_dir (v : V) : originalDirection v ∈ hull.direction := by
    have direction := vsub_mem_direction (anchor_mem (Pi.single v 1)) (anchor_mem 0)
    change ((Pi.single v 1 : V → F₂), oneHot hole) - (0, oneHot hole) ∈ hull.direction at direction
    simpa [originalDirection] using direction
  have selector_dir (c : C) (i : I) : selectorDirection hole c i ∈ hull.direction := by
    obtain ⟨x, holds⟩ := inhabitedGuard c i
    let slot := Function.update hole c i
    have changed : (x, oneHot slot) ∈ hull := by
      apply subset_affineSpan F₂ _
      apply oneHot_models
      intro j selected
      by_cases same : j = c
      · subst j
        simpa [slot] using holds
      · exact (missing j (by simpa [slot, same] using selected)).elim
    have direction := vsub_mem_direction changed (anchor_mem x)
    change (x, oneHot slot) - (x, oneHot hole) ∈ hull.direction at direction
    have sameDirection : (x, oneHot slot) - (x, oneHot hole) = selectorDirection hole c i := by
      apply Prod.ext
      · simp [selectorDirection]
      · funext j k
        by_cases same : j = c
        · subst j
          simp [oneHot, slot, selectorDirection]
        · simp [oneHot, slot, selectorDirection, Pi.single_apply, same]
    rwa [sameDirection] at direction
  refine le_antisymm (affineSpan_le.mpr ?_) ?_
  · intro a h
    exact h.1
  intro a ha
  let low : Assignment V C I := (0, oneHot hole)
  let d := a - low
  have zeroSum (c : C) : ∑ i, d.2 c i = 0 := by
    change ∑ i, (a.2 c i - oneHot hole c i) = 0
    have aOdd : ∑ i, a.2 c i = 1 := ha c
    have lowOdd : ∑ i, oneHot hole c i = 1 := oneHot_in_context (0 : V → F₂) hole c
    rw [Finset.sum_sub_distrib, aOdd, lowOdd, sub_self]
  have orig_mem : (d.1, 0) ∈ hull.direction := by
    rw [← sum_original_directions d]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (orig_dir v)
  have sel_mem : (0, d.2) ∈ hull.direction := by
    rw [← sum_selector_directions hole d zeroSum]
    exact Submodule.sum_mem _ fun c _ =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (selector_dir c i)
  have d_mem : d ∈ hull.direction := by
    convert Submodule.add_mem _ orig_mem sel_mem using 1
    apply Prod.ext <;> simp
  have inside := vadd_mem_of_mem_direction d_mem (anchor_mem 0)
  change a - low + low ∈ hull at inside
  simpa using inside

theorem tighten_fixed {W : Type} [AddCommGroup W] [Module F₂ W]
    (guard : Guard V C I) (checked : C → I → Prop)
    (inhabitedGuard : ∀ c i, ∃ x, guard c i x)
    (hole : C → I) (missing : ∀ c, ¬checked c (hole c))
    (b : AffineHullPropagation.Block (Assignment V C I) W)
    (faithful : ∀ a, b.view a ∈ b.allowed ↔ Compatible guard checked a) :
    AffineHullPropagation.tighten b (parityContext V C I) = parityContext V C I := by
  apply le_antisymm (AffineHullPropagation.tighten_le _ _)
  calc
    parityContext V C I = affineSpan F₂ (models guard checked) :=
      (hull_eq_context guard checked inhabitedGuard hole missing).symm
    _ ≤ AffineHullPropagation.tighten b (parityContext V C I) :=
      affineSpan_le.mpr fun a h =>
        AffineHullPropagation.tighten_preserves b _ h.1 ((faithful a).mpr h.2)

end GuardedParityHull

#print axioms GuardedParityHull.projection_iff
#print axioms GuardedParityHull.hull_eq_context
#print axioms GuardedParityHull.tighten_fixed
