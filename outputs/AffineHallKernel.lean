import AffineBoundaryTree
import Mathlib.Data.Finset.Max

/-! Removing affine clauses by choosing linearly independent representatives
    modulo the rows that must retain their values. -/

namespace AffineHallKernel

open AffineScopeJoin AffinePivotDefect Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

private theorem assign_independent {I : Type} (row : I → V)
    (independent : LinearIndependent F₂ row) (values : I → F₂) :
    ∃ f : V →ₗ[F₂] F₂, ∀ i, f (row i) = values i := by
  classical
  let h := independent.linearIndepOn_id
  let basis := Basis.extend h
  let coordinates : (i : h.extend (Set.subset_univ (Set.range row))) → F₂ :=
    fun i => if inRange : i.val ∈ Set.range row then values (Classical.choose inRange) else 0
  let f := basis.constr F₂ coordinates
  refine ⟨f, fun i => ?_⟩
  have inside : row i ∈ Set.range row := ⟨i, rfl⟩
  let j : h.extend (Set.subset_univ (Set.range row)) :=
    ⟨row i, Basis.subset_extend h inside⟩
  have rowEq : basis j = row i := Basis.extend_apply_self h j
  rw [← rowEq, Basis.constr_basis]
  change (if m : row i ∈ Set.range row then values (Classical.choose m) else 0) = values i
  rw [dite_eq_left inside]
  exact congrArg values (independent.injective (Classical.choose_spec inside))

theorem assign_relative {I : Type} (H : Submodule F₂ V) (f : Section H)
    (row : I → V) (values : I → F₂)
    (independent : LinearIndependent F₂ (fun i => H.mkQ (row i))) :
    ∃ g : V →ₗ[F₂] F₂, g.comp H.subtype = f ∧ ∀ i, g (row i) = values i := by
  obtain ⟨Q, complement⟩ := H.exists_isCompl
  let base := f.comp (H.projectionOnto Q complement)
  obtain ⟨extra, atRows⟩ :=
    assign_independent _ independent (fun i => values i - base (row i))
  refine ⟨base + extra.comp H.mkQ, ?_, ?_⟩
  · ext x
    have zero := (AffineBatchProjection.quotient_eq_zero H x.val).2 x.property
    change f (H.projectionOnto Q complement x.val) + extra (H.mkQ x.val) = f x
    rw [H.projectionOnto_apply_left complement x, zero, map_zero, add_zero]
  · intro i
    change base (row i) + extra (H.mkQ (row i)) = values i
    rw [atRows, add_sub_cancel]

section Family

variable {I : Type} [DecidableEq I]

def scope (cs : I → Clause V) (s : Finset I) : Submodule F₂ V :=
  Submodule.span F₂ {row | ∃ i ∈ s, ∃ lit ∈ cs i, lit.1 = row}

omit [DecidableEq I] in
theorem row_mem_scope (cs : I → Clause V) {s : Finset I} {i : I}
    (hi : i ∈ s) {lit : V × F₂} (hl : lit ∈ cs i) : lit.1 ∈ scope cs s :=
  Submodule.subset_span ⟨i, hi, lit, hl, rfl⟩

omit [DecidableEq I] in
theorem scope_mono (cs : I → Clause V) {s t : Finset I} (included : s ⊆ t) :
    scope cs s ≤ scope cs t := by
  apply Submodule.span_mono
  rintro _ ⟨i, hi, lit, hl, rfl⟩
  exact ⟨i, included hi, lit, hl, rfl⟩

theorem scope_union (cs : I → Clause V) (s t : Finset I) :
    scope cs (s ∪ t) = scope cs s ⊔ scope cs t := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, lit, hl, rfl⟩
    rcases Finset.mem_union.mp hi with left | right
    · exact Submodule.mem_sup_left (row_mem_scope cs left hl)
    · exact Submodule.mem_sup_right (row_mem_scope cs right hl)
  · exact sup_le (scope_mono cs Finset.subset_union_left) (scope_mono cs Finset.subset_union_right)

def Models (cs : I → Clause V) (s : Finset I) (f : V →ₗ[F₂] F₂) : Prop :=
  ∀ i ∈ s, ∃ lit ∈ cs i, f lit.1 = lit.2

def HasRemoval (cs : I → Clause V) (all keep : Finset I) : Prop :=
  ∃ choose : (all \ keep : Finset I) → V × F₂,
    (∀ i, choose i ∈ cs i.val) ∧
      LinearIndependent F₂ (fun i => (scope cs keep).mkQ (choose i).1)

theorem removal_lifts (cs : I → Clause V) (all keep : Finset I)
    (removal : HasRemoval cs all keep) (f : V →ₗ[F₂] F₂) (ok : Models cs keep f) :
    ∃ g : V →ₗ[F₂] F₂, Models cs all g ∧
      g.comp (scope cs keep).subtype = f.comp (scope cs keep).subtype := by
  obtain ⟨choose, mem, independent⟩ := removal
  obtain ⟨g, agrees, values⟩ := assign_relative (scope cs keep)
    (f.comp (scope cs keep).subtype) (fun i => (choose i).1) (fun i => (choose i).2) independent
  refine ⟨g, ?_, agrees⟩
  intro i hi
  by_cases retained : i ∈ keep
  · obtain ⟨lit, hl, satisfied⟩ := ok i retained
    have value := LinearMap.congr_fun agrees ⟨lit.1, row_mem_scope cs retained hl⟩
    exact ⟨lit, hl, value.trans satisfied⟩
  · let j : (all \ keep : Finset I) := ⟨i, Finset.mem_sdiff.mpr ⟨hi, retained⟩⟩
    exact ⟨choose j, mem j, values j⟩

theorem removal_exact (cs : I → Clause V) {all keep : Finset I}
    (included : keep ⊆ all) (removal : HasRemoval cs all keep) :
    (∃ f, Models cs all f) ↔ ∃ f, Models cs keep f := by
  constructor
  · rintro ⟨f, ok⟩
    exact ⟨f, fun i hi => ok i (included hi)⟩
  · rintro ⟨f, ok⟩
    obtain ⟨g, hg, _⟩ := removal_lifts cs all keep removal f ok
    exact ⟨g, hg⟩

/-- A globally independent partial choice certifies removal when it covers the
    deleted clauses and its retained rows span the entire retained scope. -/
theorem removal_certificate (cs : I → Clause V) {all keep picked : Finset I}
    (choice : picked → V × F₂) (valid : ∀ i, choice i ∈ cs i.val)
    (independent : LinearIndependent F₂ (fun i => (choice i).1))
    (covers : all \ keep ⊆ picked)
    (saturated : scope cs keep ≤
      Submodule.span F₂ ((fun i : picked => (choice i).1) '' {i | i.val ∈ keep})) :
    HasRemoval cs all keep := by
  let index : (all \ keep : Finset I) → picked := fun i => ⟨i.val, covers i.property⟩
  have injective : Function.Injective index :=
    fun _ _ same => Subtype.ext (congrArg (fun j : picked => j.val) same)
  refine ⟨choice ∘ index, fun i => valid (index i), ?_⟩
  have separate : Disjoint {i : picked | i.val ∉ keep} {i : picked | i.val ∈ keep} :=
    Set.disjoint_left.mpr (fun _ notMem mem => notMem mem)
  have disjointSpans := independent.disjoint_span_image separate
  have removedRows : Set.range (fun i => (choice (index i)).1) ⊆
      (fun i : picked => (choice i).1) '' {i | i.val ∉ keep} := by
    rintro _ ⟨i, rfl⟩
    exact ⟨index i, (Finset.mem_sdiff.mp i.property).2, rfl⟩
  apply (independent.comp index injective).map
  rw [Submodule.ker_mkQ]
  exact (disjointSpans.mono_left (Submodule.span_mono removedRows)).mono_right saturated

noncomputable def deficiency (cs : I → Clause V) (s : Finset I) : ℤ :=
  (s.card : ℤ) - (finrank F₂ (scope cs s) : ℤ)

def chosenSpan {picked : Finset I} (choice : picked → V × F₂) (s : Finset I) : Submodule F₂ V :=
  Submodule.span F₂ ((fun i : picked => (choice i).1) '' {i | i.val ∈ s})

omit [DecidableEq I] in
theorem chosenSpan_le_scope (cs : I → Clause V) {picked : Finset I}
    (choice : picked → V × F₂) (valid : ∀ i, choice i ∈ cs i.val) (s : Finset I) :
    chosenSpan choice s ≤ scope cs s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, hi, rfl⟩
  exact row_mem_scope cs hi (valid i)

theorem chosenSpan_rank {picked : Finset I} (choice : picked → V × F₂)
    (independent : LinearIndependent F₂ (fun i => (choice i).1)) (s : Finset I) :
    finrank F₂ (chosenSpan choice s) = (s ∩ picked).card := by
  let index : (s ∩ picked : Finset I) → picked := fun i =>
    ⟨i.val, (Finset.mem_inter.mp i.property).2⟩
  let rows := fun i => (choice (index i)).1
  have injective : Function.Injective index :=
    fun _ _ same => Subtype.ext (congrArg (fun j : picked => j.val) same)
  have carriers : Set.range rows = (fun i : picked => (choice i).1) '' {i | i.val ∈ s} := by
    ext row
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index i, (Finset.mem_inter.mp i.property).1, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i.val, Finset.mem_inter.mpr ⟨hi, i.property⟩⟩, rfl⟩
  have indepRows : LinearIndependent F₂ rows := independent.comp index injective
  unfold chosenSpan
  rw [← carriers, finrank_span_eq_card indepRows, Fintype.card_coe]

def Requires (cs : I → Clause V) {picked : Finset I} (choice : picked → V × F₂)
    (i : I) (j : picked) : Prop :=
  ∃ lit ∈ cs i, lit.1 ∉ chosenSpan choice (picked.erase j.val)

inductive Reached (cs : I → Clause V) (all : Finset I) {picked : Finset I}
    (choice : picked → V × F₂) : I → Prop where
  | missing {i : I} (inside : i ∈ all \ picked) : Reached cs all choice i
  | step {i : I} (prior : Reached cs all choice i) (j : picked)
      (dependency : Requires cs choice i j) : Reached cs all choice j.val

/-- A reached, saturated set and the independent choices certify that the
    reached set is the least maximizer of deficiency. -/
theorem reached_certificate_least [FiniteDimensional F₂ V] (cs : I → Clause V)
    {all keep picked : Finset I} (choice : picked → V × F₂)
    (valid : ∀ i, choice i ∈ cs i.val)
    (independent : LinearIndependent F₂ (fun i => (choice i).1))
    (included : keep ⊆ all) (covers : all \ keep ⊆ picked)
    (saturated : scope cs keep ≤ chosenSpan choice keep)
    (reaches : ∀ i ∈ keep, Reached cs all choice i) :
    (∀ s ⊆ all, deficiency cs s ≤ deficiency cs keep) ∧
    ∀ s ⊆ all, deficiency cs s = deficiency cs keep → keep ⊆ s := by
  have rankCount := chosenSpan_rank choice independent
  have rankKeep : finrank F₂ (scope cs keep) = (keep ∩ picked).card := by
    rw [le_antisymm saturated (chosenSpan_le_scope cs choice valid keep), rankCount]
  have missingEq : keep \ picked = all \ picked := by
    ext i
    constructor
    · intro hi
      obtain ⟨kept, missing⟩ := Finset.mem_sdiff.mp hi
      exact Finset.mem_sdiff.mpr ⟨included kept, missing⟩
    · intro hi
      obtain ⟨inAll, missing⟩ := Finset.mem_sdiff.mp hi
      refine Finset.mem_sdiff.mpr ⟨?_, missing⟩
      by_contra notKept
      exact missing (covers (Finset.mem_sdiff.mpr ⟨inAll, notKept⟩))
  have target : deficiency cs keep = ((all \ picked).card : ℤ) := by
    have count := Finset.card_sdiff_add_card_inter keep picked
    rw [missingEq] at count
    unfold deficiency
    omega
  have comparison (s : Finset I) (hs : s ⊆ all) :
      deficiency cs s ≤ ((s \ picked).card : ℤ) ∧ (s \ picked).card ≤ (all \ picked).card := by
    have rankLow := Submodule.finrank_mono (chosenSpan_le_scope cs choice valid s)
    rw [rankCount] at rankLow
    have count := Finset.card_sdiff_add_card_inter s picked
    refine ⟨?_, Finset.card_le_card (Finset.sdiff_subset_sdiff_left picked hs)⟩
    unfold deficiency
    omega
  refine ⟨fun s hs => ?_, ?_⟩
  · have bounds := comparison s hs
    omega
  · intro s hs atMax
    have bounds := comparison s hs
    have equalMissing : s \ picked = all \ picked := by
      apply Finset.eq_of_subset_of_card_le (Finset.sdiff_subset_sdiff_left picked hs)
      omega
    have sSaturated : scope cs s ≤ chosenSpan choice s := by
      apply le_of_eq
      apply Eq.symm
      apply Submodule.eq_of_le_of_finrank_le (chosenSpan_le_scope cs choice valid s)
      rw [rankCount]
      have count := Finset.card_sdiff_add_card_inter s picked
      rw [equalMissing] at count
      unfold deficiency at atMax
      rw [rankKeep] at atMax
      have keptCount := Finset.card_sdiff_add_card_inter keep picked
      rw [missingEq] at keptCount
      omega
    have reachedIn : ∀ i, Reached cs all choice i → i ∈ s := by
      intro i derivation
      induction derivation with
      | missing inside =>
          rw [← equalMissing] at inside
          exact (Finset.mem_sdiff.mp inside).1
      | step _ j dependency priorIn =>
          by_contra outside
          obtain ⟨lit, hl, used⟩ := dependency
          apply used
          apply Submodule.span_mono ?_ (sSaturated (row_mem_scope cs priorIn hl))
          rintro _ ⟨k, hk, rfl⟩
          have diff : k.val ≠ j.val := fun equal => outside (equal ▸ hk)
          exact ⟨k, Finset.mem_erase.mpr ⟨diff, k.property⟩, rfl⟩
    exact fun i hi => reachedIn i (reaches i hi)

theorem deficiency_supermodular [FiniteDimensional F₂ V] (cs : I → Clause V) (s t : Finset I) :
    deficiency cs s + deficiency cs t ≤ deficiency cs (s ∪ t) + deficiency cs (s ∩ t) := by
  have common : scope cs (s ∩ t) ≤ scope cs s ⊓ scope cs t :=
    le_inf (scope_mono cs Finset.inter_subset_left) (scope_mono cs Finset.inter_subset_right)
  have shared := Submodule.finrank_mono common
  have dimension := Submodule.finrank_sup_add_finrank_inf_eq (scope cs s) (scope cs t)
  rw [← scope_union] at dimension
  have cards := Finset.card_union_add_card_inter s t
  unfold deficiency
  omega

def Admissible (cs : I → Clause V) (all keep : Finset I) : Prop :=
  keep ⊆ all ∧ ∀ s : Finset I, keep ⊆ s → s ⊆ all → deficiency cs s ≤ deficiency cs keep

theorem removal_admissible [FiniteDimensional F₂ V] (cs : I → Clause V) {all keep : Finset I}
    (included : keep ⊆ all) (removal : HasRemoval cs all keep) : Admissible cs all keep := by
  refine ⟨included, ?_⟩
  intro s keepIn sIn
  obtain ⟨choose, mem, independent⟩ := removal
  let inj : (s \ keep : Finset I) → (all \ keep : Finset I) := fun i =>
    ⟨i.val, Finset.mem_sdiff.mpr ⟨sIn (Finset.mem_sdiff.mp i.property).1,
      (Finset.mem_sdiff.mp i.property).2⟩⟩
  have injective : Function.Injective inj :=
    fun _ _ eq => Subtype.ext (congrArg (fun j : (all \ keep : Finset I) => j.val) eq)
  let H := scope cs keep
  let rows := fun i => H.mkQ (choose (inj i)).1
  have indep : LinearIndependent F₂ rows := independent.comp inj injective
  have inside : Submodule.span F₂ (Set.range rows) ≤ (scope cs s).map H.mkQ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨_, row_mem_scope cs (Finset.mem_sdiff.mp i.property).1 (mem (inj i)), rfl⟩
  have spanRank := Submodule.finrank_mono inside
  rw [finrank_span_eq_card indep, Fintype.card_coe] at spanRank
  have balance := AffineBatchProjection.map_rank_balance (scope cs s) H
  rw [inf_eq_right.mpr (scope_mono cs keepIn)] at balance
  have count := Finset.card_sdiff_of_subset keepIn
  have less := Finset.card_le_card keepIn
  unfold deficiency
  change finrank F₂ ((scope cs s).map H.mkQ) + finrank F₂ (scope cs keep) =
    finrank F₂ (scope cs s) at balance
  omega

theorem exists_least_admissible [FiniteDimensional F₂ V] (cs : I → Clause V) (all : Finset I) :
    ∃ core : Finset I,
      (core ⊆ all ∧ ∀ s ⊆ all, deficiency cs s ≤ deficiency cs core) ∧
      Admissible cs all core ∧
      ∀ r, Admissible cs all r → core ⊆ r := by
  classical
  obtain ⟨m, hm, largest⟩ := Finset.exists_max_image all.powerset (deficiency cs)
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  let maxima := all.powerset.filter (fun s => deficiency cs s = deficiency cs m)
  have nonempty : maxima.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩
  obtain ⟨core, hc, smallest⟩ :=
    Finset.exists_max_image maxima (fun s => -(s.card : ℤ)) nonempty
  obtain ⟨included, equals⟩ := Finset.mem_filter.mp hc
  have coreIn := Finset.mem_powerset.mp included
  have maxCore : ∀ s ⊆ all, deficiency cs s ≤ deficiency cs core := by
    intro s hs
    rw [equals]
    exact largest s (Finset.mem_powerset.mpr hs)
  refine ⟨core, ⟨coreIn, maxCore⟩, ⟨coreIn, fun s _ => maxCore s⟩, ?_⟩
  intro r hr
  have unionIn : core ∪ r ⊆ all := Finset.union_subset coreIn hr.1
  have interIn : core ∩ r ⊆ all := Finset.inter_subset_left.trans coreIn
  have unionBound := hr.2 (core ∪ r) Finset.subset_union_right unionIn
  have interBound := maxCore (core ∩ r) interIn
  have comparison := deficiency_supermodular cs core r
  have equalMax : deficiency cs (core ∩ r) = deficiency cs m := by omega
  have small := smallest (core ∩ r) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr interIn, equalMax⟩)
  have cards : core.card ≤ (core ∩ r).card := by omega
  have equal := Finset.eq_of_subset_of_card_le Finset.inter_subset_left cards
  exact equal ▸ Finset.inter_subset_right

/-- The reachability certificate proves both sound elimination and maximality
    among eliminations by independent quotient representatives. -/
theorem reached_certificate_optimal [FiniteDimensional F₂ V] (cs : I → Clause V)
    {all keep picked : Finset I} (choice : picked → V × F₂)
    (valid : ∀ i, choice i ∈ cs i.val)
    (independent : LinearIndependent F₂ (fun i => (choice i).1))
    (included : keep ⊆ all) (covers : all \ keep ⊆ picked)
    (saturated : scope cs keep ≤ chosenSpan choice keep)
    (reaches : ∀ i ∈ keep, Reached cs all choice i) :
    HasRemoval cs all keep ∧
      ∀ r ⊆ all, HasRemoval cs all r → keep ⊆ r := by
  have ⟨bound, least⟩ :=
    reached_certificate_least cs choice valid independent included covers saturated reaches
  obtain ⟨core, ⟨coreIn, coreMax⟩, _, coreLeast⟩ := exists_least_admissible cs all
  have keepInCore := least core coreIn (le_antisymm (bound core coreIn) (coreMax keep included))
  refine ⟨removal_certificate cs choice valid independent covers saturated, ?_⟩
  intro r rIn removal
  exact keepInCore.trans (coreLeast r (removal_admissible cs rIn removal))

/-- If the retained scope already contains a group of rows, admissibility
    forces all of that group's clauses to be retained. -/
theorem admissible_keeps_contained [FiniteDimensional F₂ V] (cs : I → Clause V)
    {all keep group : Finset I} (admissible : Admissible cs all keep) (inside : group ⊆ all)
    (noNewRows : scope cs group ≤ scope cs keep) : group ⊆ keep := by
  have bound := admissible.2 (keep ∪ group) Finset.subset_union_left
    (Finset.union_subset admissible.1 inside)
  rw [deficiency, deficiency, scope_union, sup_eq_left.mpr noNewRows] at bound
  have cardBound : (keep ∪ group).card ≤ keep.card := by omega
  have equal := Finset.eq_of_subset_of_card_le Finset.subset_union_left cardBound
  exact equal ▸ Finset.subset_union_right

/-- An overfull same-scope group survives every application of the rule. -/
theorem admissible_keeps_overfull [FiniteDimensional F₂ V] (cs : I → Clause V)
    {all keep group : Finset I} (admissible : Admissible cs all keep) (inside : group ⊆ all)
    (overfull : finrank F₂ (scope cs group) < group.card)
    (sameScope : ∀ i ∈ group, scope cs group ≤ scope cs {i}) : group ⊆ keep := by
  by_cases meet : (keep ∩ group).Nonempty
  · obtain ⟨i, hi⟩ := meet
    obtain ⟨left, right⟩ := Finset.mem_inter.mp hi
    exact admissible_keeps_contained cs admissible inside
      ((sameScope i right).trans (scope_mono cs (Finset.singleton_subset_iff.mpr left)))
  · have disjoint : Disjoint keep group := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp meet)
    have count := Finset.card_union_of_disjoint disjoint
    have rankBound := Submodule.finrank_sup_add_finrank_inf_eq (scope cs keep) (scope cs group)
    have bound := admissible.2 (keep ∪ group) Finset.subset_union_left
      (Finset.union_subset admissible.1 inside)
    rw [deficiency, deficiency, scope_union] at bound
    omega

end Family

end AffineHallKernel

#print axioms AffineHallKernel.assign_relative
#print axioms AffineHallKernel.removal_exact
#print axioms AffineHallKernel.removal_certificate
#print axioms AffineHallKernel.reached_certificate_least
#print axioms AffineHallKernel.removal_admissible
#print axioms AffineHallKernel.exists_least_admissible
#print axioms AffineHallKernel.reached_certificate_optimal
#print axioms AffineHallKernel.admissible_keeps_overfull
