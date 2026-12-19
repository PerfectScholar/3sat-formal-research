import AffineBoundaryTree
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Exact elimination of a group, canonical linear support, and forced rows. -/

namespace AffineRelationContraction

open AffineScopeJoin AffinePivotDefect Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Witness (V : Type) [AddCommGroup V] [Module F₂ V] := Module.Dual F₂ V

def profile (S O : Submodule F₂ V) (good : Section S → Prop) :
    Section (Boundary S O) → Prop :=
  Trace inf_le_left good

theorem profile_lifts (S O : Submodule F₂ V) (good : Section S → Prop)
    (outside : Section O) (allowed : profile S O good (restrict inf_le_right outside)) :
    ∃ f : Witness V, good (f.comp S.subtype) ∧ f.comp O.subtype = outside := by
  obtain ⟨inside, satisfies, agrees⟩ := allowed
  obtain ⟨both, onS, onO⟩ := glue inside outside agrees
  obtain ⟨Q, complement⟩ := (S ⊔ O).exists_isCompl
  let f := both.comp ((S ⊔ O).projectionOnto Q complement)
  refine ⟨f, ?_, ?_⟩
  · have same : f.comp S.subtype = inside := by
      ext x
      change both ((S ⊔ O).projectionOnto Q complement x.val) = inside x
      rw [(S ⊔ O).projectionOnto_apply_of_mem_left complement (Submodule.mem_sup_left x.property)]
      exact LinearMap.congr_fun onS x
    exact same.symm ▸ satisfies
  · ext x
    change both ((S ⊔ O).projectionOnto Q complement x.val) = outside x
    rw [(S ⊔ O).projectionOnto_apply_of_mem_left complement (Submodule.mem_sup_right x.property)]
    exact LinearMap.congr_fun onO x

theorem profile_exact (S O : Submodule F₂ V) (good : Section S → Prop)
    (outside : Section O) :
    profile S O good (restrict inf_le_right outside) ↔
      ∃ f : Witness V, good (f.comp S.subtype) ∧ f.comp O.subtype = outside := by
  refine ⟨profile_lifts S O good outside, ?_⟩
  rintro ⟨f, holds, rfl⟩
  exact ⟨f.comp S.subtype, holds, rfl⟩

theorem elimination_exact (S O : Submodule F₂ V)
    (inside : Section S → Prop) (outside : Section O → Prop) :
    (∃ f : Witness V, inside (f.comp S.subtype) ∧ outside (f.comp O.subtype)) ↔
      ∃ o : Section O, outside o ∧ profile S O inside (restrict inf_le_right o) := by
  constructor
  · rintro ⟨f, satisfies, ok⟩
    exact ⟨f.comp O.subtype, ok, ⟨f.comp S.subtype, satisfies, rfl⟩⟩
  · rintro ⟨o, ok, transition⟩
    obtain ⟨f, satisfies, same⟩ := profile_lifts S O inside o transition
    exact ⟨f, satisfies, same.symm ▸ ok⟩

theorem elimination_rank [FiniteDimensional F₂ V] (S O : Submodule F₂ V) :
    finrank F₂ (S ⊔ O : Submodule F₂ V) + finrank F₂ (Boundary S O) =
      finrank F₂ O + finrank F₂ S := by
  rw [add_comm (finrank F₂ O)]
  exact Submodule.finrank_sup_add_finrank_inf_eq S O

/-- Translations preserving the complete relation, including rejected values. -/
def periods (good : Witness V → Prop) : Submodule F₂ (Witness V) where
  carrier := {d | ∀ a, good (a + d) ↔ good a}
  zero_mem' := fun a => by rw [add_zero]
  add_mem' := by
    intro d e pd pe a
    rw [← add_assoc, pe (a + d), pd a]
  smul_mem' := by
    intro b d pd
    rcases bit_cases b with rfl | rfl
    · simp
    · simpa only [one_smul] using pd

def DependsOn (U : Submodule F₂ V) (good : Witness V → Prop) : Prop :=
  ∀ a b, a.comp U.subtype = b.comp U.subtype → (good a ↔ good b)

def essential (good : Witness V → Prop) : Submodule F₂ V :=
  (periods good).dualCoannihilator

private theorem restriction_eq_iff {U : Submodule F₂ V} (a b : Witness V) :
    a.comp U.subtype = b.comp U.subtype ↔ a - b ∈ U.dualAnnihilator := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro same x hx
    exact sub_eq_zero.mpr (LinearMap.congr_fun same ⟨x, hx⟩)
  · intro same
    ext x
    exact sub_eq_zero.mp (same x.val x.property)

theorem depends_iff_annihilator_le (U : Submodule F₂ V) (good : Witness V → Prop) :
    DependsOn U good ↔ U.dualAnnihilator ≤ periods good := by
  constructor
  · intro depends d zero a
    apply depends (a + d) a
    apply (restriction_eq_iff _ _).2
    rwa [show a + d - a = d by abel]
  · intro inclusion a b same
    have period := inclusion ((restriction_eq_iff a b).1 same)
    have atB := period b
    rwa [show b + (a - b) = a by abel] at atB

theorem essential_le_iff [FiniteDimensional F₂ V] (U : Submodule F₂ V)
    (good : Witness V → Prop) : essential good ≤ U ↔ DependsOn U good := by
  rw [depends_iff_annihilator_le, ← Subspace.dualAnnihilator_le_dualAnnihilator_iff]
  rw [essential, Subspace.dualCoannihilator_dualAnnihilator_eq]

theorem essential_rank [FiniteDimensional F₂ V] (good : Witness V → Prop) :
    finrank F₂ (essential good) + finrank F₂ (periods good) = finrank F₂ V := by
  rw [add_comm, essential]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

theorem factors_iff (U : Submodule F₂ V) (good : Witness V → Prop) :
    DependsOn U good ↔
      ∃ summary : Section U → Prop, ∀ a, good a ↔ summary (a.comp U.subtype) := by
  constructor
  · intro depends
    refine ⟨fun sig => ∃ b : Witness V, good b ∧ b.comp U.subtype = sig, fun a => ?_⟩
    constructor
    · intro ok
      exact ⟨a, ok, rfl⟩
    · rintro ⟨b, ok, same⟩
      exact (depends b a same).mp ok
  · rintro ⟨summary, exactness⟩ a b same
    rw [exactness, exactness, same]

theorem canonical_profile [FiniteDimensional F₂ V] (S O : Submodule F₂ V)
    (inside : Section S → Prop) :
    ∃ summary : Section (essential (profile S O inside)) → Prop,
      ∀ outside : Section O,
        summary ((restrict inf_le_right outside).comp
          (essential (profile S O inside)).subtype) ↔
        ∃ f : Witness V, inside (f.comp S.subtype) ∧ f.comp O.subtype = outside := by
  have depends := (essential_le_iff (essential (profile S O inside))
    (profile S O inside)).mp le_rfl
  obtain ⟨summary, exactness⟩ := (factors_iff _ _).mp depends
  exact ⟨summary, fun outside =>
    (exactness (restrict inf_le_right outside)).symm.trans (profile_exact S O inside outside)⟩

def variations (good : Witness V → Prop) (center : Witness V) :
    Submodule F₂ (Witness V) :=
  Submodule.span F₂ {d | ∃ a, good a ∧ d = a - center}

def forced (good : Witness V → Prop) (center : Witness V) : Submodule F₂ V :=
  (variations good center).dualCoannihilator

theorem mem_forced_iff (good : Witness V → Prop) (center : Witness V) (row : V) :
    row ∈ forced good center ↔ ∀ a, good a → a row = center row := by
  rw [forced, Submodule.mem_dualCoannihilator]
  constructor
  · intro vanishes a accepted
    exact sub_eq_zero.mp (vanishes (a - center) (Submodule.subset_span ⟨a, accepted, rfl⟩))
  · intro constant
    have vanishes : variations good center ≤ LinearMap.ker (Module.Dual.eval F₂ V row) := by
      apply Submodule.span_le.mpr
      rintro d ⟨a, accepted, rfl⟩
      apply LinearMap.mem_ker.mpr
      exact sub_eq_zero.mpr (constant a accepted)
    exact fun a ha => LinearMap.mem_ker.mp (vanishes ha)

theorem forced_le_essential (good : Witness V → Prop) (center : Witness V)
    (model : good center) : forced good center ≤ essential good := by
  have included : periods good ≤ variations good center := by
    intro d period
    exact Submodule.subset_span
      ⟨center + d, (period center).mpr model, by abel⟩
  intro row hrow
  rw [forced, Submodule.mem_dualCoannihilator] at hrow
  rw [essential, Submodule.mem_dualCoannihilator]
  exact fun a ha => hrow a (included ha)

theorem forced_quotient_exact (good : Witness V → Prop) (center : Witness V) :
    let H := forced good center
    (∃ f, good f) ↔ ∃ y : Witness (V ⧸ H), good (center + y.comp H.mkQ) := by
  intro H
  constructor
  · rintro ⟨f, model⟩
    have vanishes : H ≤ LinearMap.ker (f - center) := by
      intro row inside
      exact LinearMap.mem_ker.mpr
        (sub_eq_zero.mpr ((mem_forced_iff good center row).mp inside f model))
    let y := H.liftQ (f - center) vanishes
    have recovered : center + y.comp H.mkQ = f := by
      ext row
      change center row + y (H.mkQ row) = f row
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      change center row + (f row - center row) = f row
      abel
    exact ⟨y, recovered.symm ▸ model⟩
  · rintro ⟨y, model⟩
    exact ⟨_, model⟩

theorem quotient_active_rank [FiniteDimensional F₂ V] (H W : Submodule F₂ V)
    (active : H ≤ W) :
    finrank F₂ (W.map H.mkQ) + finrank F₂ H = finrank F₂ W := by
  have balance := AffineBatchProjection.map_rank_balance W H
  rw [show W ⊓ H = H from inf_eq_right.mpr active] at balance
  exact balance

theorem periods_of_affine_fiber (D : Submodule F₂ (Witness V)) (center : Witness V) :
    periods (fun a : Witness V => a - center ∈ D) = D := by
  apply le_antisymm
  · intro d period
    have zero : center - center ∈ D := by rw [sub_self]; exact D.zero_mem
    have h : center + d - center ∈ D := (period center).mpr zero
    rwa [show center + d - center = d by abel] at h
  · intro d hd a
    change a + d - center ∈ D ↔ a - center ∈ D
    rw [show a + d - center = (a - center) + d by abel]
    constructor
    · intro inside
      have sub := D.sub_mem inside hd
      rwa [add_sub_cancel_right] at sub
    · exact fun inside => D.add_mem inside hd

/-- Renormalization can be charged to its parent step. Each merge consumes
    a factor, and each positive forced quotient consumes active rank. -/
theorem reduction_step_bound (numFactors activeRank : ℕ → ℕ) (steps : ℕ)
    (progress : ∀ i < steps,
      numFactors (i + 1) ≤ numFactors i ∧ activeRank (i + 1) ≤ activeRank i ∧
      (numFactors (i + 1) < numFactors i ∨ activeRank (i + 1) < activeRank i)) :
    steps + numFactors steps + activeRank steps ≤ numFactors 0 + activeRank 0 := by
  have step (i : ℕ) (lt : i < steps) :
      1 + numFactors (i + 1) + activeRank (i + 1) ≤ numFactors i + activeRank i := by
    obtain ⟨fewer, lower, strict⟩ := progress i lt
    rcases strict with strict | strict <;> omega
  have all (i : ℕ) (within : i ≤ steps) :
      i + numFactors i + activeRank i ≤ numFactors 0 + activeRank 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
        have prior := ih (by omega)
        have next := step i (by omega)
        omega
  exact all steps le_rfl

end AffineRelationContraction

#print axioms AffineRelationContraction.elimination_exact
#print axioms AffineRelationContraction.elimination_rank
#print axioms AffineRelationContraction.essential_le_iff
#print axioms AffineRelationContraction.essential_rank
#print axioms AffineRelationContraction.canonical_profile
#print axioms AffineRelationContraction.mem_forced_iff
#print axioms AffineRelationContraction.forced_le_essential
#print axioms AffineRelationContraction.forced_quotient_exact
#print axioms AffineRelationContraction.quotient_active_rank
#print axioms AffineRelationContraction.periods_of_affine_fiber
#print axioms AffineRelationContraction.reduction_step_bound
