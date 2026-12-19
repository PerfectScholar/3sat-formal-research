import ScopePadding

/-! A single variable's incident clauses already exceed the scope cap. -/
namespace ScopePadding

open Cslib.Logic.PL Finset DistinctSupports SupportBlindRecovery

private theorem triple_label {a b v : Nat} {sign : Bool} (seen : (v, sign) ∈ triple a b) :
    v = 0 ∨ v = a ∨ v = b := by
  simp only [triple, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at seen
  tauto

private theorem fence_one (cap v : Nat) (within : v < fenceSize cap) :
    ∃ c ∈ fence cap, (0, true) ∈ c ∧ (v, true) ∈ c := by
  unfold fenceSize at within
  by_cases small : v ≤ 1
  · refine ⟨triple 1 2, fence_mem cap 1 2 (by decide) (by decide) (by simp [fenceSize]), ?_, ?_⟩
    · simp [triple]
    · have choice : v = 0 ∨ v = 1 := by omega
      rcases choice with rfl | rfl <;> simp [triple]
  · exact ⟨triple 1 v, fence_mem cap 1 v (by decide) (by omega) (by simpa [fenceSize] using within),
      by simp [triple], by simp [triple]⟩

private theorem fence_two (cap v w : Nat) (vIn : v < fenceSize cap) (wIn : w < fenceSize cap) :
    ∃ c ∈ fence cap, (v, true) ∈ c ∧ (w, true) ∈ c := by
  by_cases same : v = w
  · subst w
    obtain ⟨c, hc, _, lit⟩ := fence_one cap v vIn
    exact ⟨c, hc, lit, lit⟩
  by_cases zeroV : v = 0
  · subst v
    exact fence_one cap w wIn
  by_cases zeroW : w = 0
  · subst w
    obtain ⟨c, hc, hub, lit⟩ := fence_one cap v vIn
    exact ⟨c, hc, lit, hub⟩
  by_cases ordered : v < w
  · exact ⟨triple v w, fence_mem cap v w (by omega) ordered wIn, by simp [triple], by simp [triple]⟩
  · exact ⟨triple w v, fence_mem cap w v (by omega) (by omega) vIn, by simp [triple], by simp [triple]⟩

private theorem name_origin (cap : Nat) (f : CNF Nat) (v : Nat) (used : v ∈ (pad cap f).vars) :
    v < fenceSize cap ∨ ∃ w ∈ f.vars, v = renamed cap w := by
  obtain ⟨c, hc, sign, lit⟩ := CNF.mem_vars.mp used
  rcases List.mem_append.mp hc with before | inside
  · rcases List.mem_append.mp before with source | extra
    · have renamedUsed : v ∈ (f.relabel (renamed cap)).vars :=
        CNF.mem_vars.mpr ⟨c, source, sign, lit⟩
      rw [CNF.vars_relabel] at renamedUsed
      obtain ⟨w, hw, labelled⟩ := List.mem_map.mp renamedUsed
      exact Or.inr ⟨w, hw, labelled.symm⟩
    · obtain ⟨w, hw, inSpokes⟩ := List.mem_flatMap.mp extra
      obtain ⟨a, _, bounded, rfl⟩ := spokes_origin cap w c inSpokes
      rcases triple_label lit with rfl | rfl | same
      · exact Or.inl (by simp [fenceSize])
      · exact Or.inl bounded
      · exact Or.inr ⟨w, CNF.mem_distinctVars.mp hw, same⟩
  · obtain ⟨a, b, _, increasing, bounded, rfl⟩ := fence_origin cap c inside
    rcases triple_label lit with rfl | rfl | rfl
    · exact Or.inl (by simp [fenceSize])
    · exact Or.inl (increasing.trans bounded)
    · exact Or.inl bounded

theorem incident_aux (cap : Nat) (f : CNF Nat) (v : Nat) (used : v ∈ (pad cap f).vars)
    (w : Nat) (bounded : w < fenceSize cap) :
    ∃ c ∈ pad cap f, touches v c = true ∧ (w, true) ∈ c := by
  have hit (c : Clause Nat) (lit : (v, true) ∈ c) : touches v c = true :=
    (touches_iff v c).mpr (support_mem.mpr ⟨(v, true), lit, rfl⟩)
  rcases name_origin cap f v used with auxiliary | ⟨original, inSource, same⟩
  · obtain ⟨c, hc, first, second⟩ := fence_two cap v w auxiliary bounded
    exact ⟨c, List.mem_append_right _ hc, hit c first, second⟩
  · subst v
    let slot := if w = 0 then 1 else w
    have within : slot < fenceSize cap := by
      by_cases h : w = 0
      · simp [slot, h, fenceSize]
      · simpa [slot, h] using bounded
    have positive : 0 < slot := by
      by_cases h : w = 0
      · simp [slot, h]
      · simp [slot, h]; omega
    have inSpokes : triple slot (renamed cap original) ∈ f.distinctVars.flatMap (spokes cap) :=
      List.mem_flatMap.mpr ⟨original, CNF.mem_distinctVars.mpr inSource, spokes_mem cap original slot positive within⟩
    refine ⟨_, List.mem_append_left _ (List.mem_append_right _ inSpokes),
      hit _ (by simp [triple]), ?_⟩
    by_cases h : w = 0 <;> simp [triple, slot, h]

private theorem scope_lower (cap : Nat) (l : List Nat) (aux : ∀ i < fenceSize cap, i ∈ l) :
    fenceSize cap ≤ l.dedup.length := by
  have subset : Finset.range (fenceSize cap) ⊆ l.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (aux i (Finset.mem_range.mp hi))
  simpa only [Finset.card_range, List.card_toFinset] using Finset.card_le_card subset

theorem single_scope (cap : Nat) (f : CNF Nat) (v : Nat) (used : v ∈ (pad cap f).vars) :
    fenceSize cap ≤ (CNF.vars ((pad cap f).filter (touches v))).dedup.length := by
  apply scope_lower
  intro i hi
  obtain ⟨c, hc, hv, hiLit⟩ := incident_aux cap f v used i hi
  exact CNF.mem_vars.mpr ⟨c, List.mem_filter.mpr ⟨hc, hv⟩, true, hiLit⟩

theorem full_scope (cap : Nat) (f : CNF Nat) : fenceSize cap ≤ (pad cap f).vars.dedup.length := by
  apply scope_lower
  intro i hi
  obtain ⟨c, hc, _, seen⟩ := fence_one cap i hi
  exact CNF.mem_vars.mpr ⟨c, List.mem_append_right _ hc, true, seen⟩

theorem pair_scope (cap : Nat) (f : CNF Nat) (p : Nat × Nat)
    (used : p ∈ AnchorCoreReduction.pairs (pad cap f)) :
    fenceSize cap ≤ (AnchorCoreReduction.core (pad cap f) p).vars.dedup.length := by
  obtain ⟨c, hc, inRow⟩ := List.mem_flatMap.mp used
  obtain ⟨l, hl, inRight⟩ := List.mem_flatMap.mp inRow
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp inRight
  have leftSeen : l.1 ∈ (pad cap f).vars :=
    CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩
  apply scope_lower
  intro i hi
  obtain ⟨d, hd, t, lit⟩ := incident_aux cap f l.1 leftSeen i hi
  exact CNF.mem_vars.mpr ⟨d, List.mem_filter.mpr ⟨hd, by simp [AnchorCoreReduction.hit, t]⟩, true, lit⟩

theorem pad_degrees (cap : Nat) (f : CNF Nat) (shape : DistinctThree f)
    (v : Nat) (used : v ∈ (pad cap f).vars) : 4 ≤ degree (pad cap f) v := by
  have many := single_scope cap f v used
  have degreeBound := CNF.numVars_le_mul_length (φ := (pad cap f).filter (touches v)) (k := 3)
    (fun c hc => ((pad_shape cap f shape).1 c (List.mem_filter.mp hc).1).1.le)
  rw [CNF.numVars, List.card_toFinset] at degreeBound
  change _ ≤ 3 * degree (pad cap f) v at degreeBound
  unfold fenceSize at many
  omega

theorem degree_selects_all (cap : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    findPins (pad cap f) = pad cap f := by
  apply List.filter_eq_self.mpr
  intro c hc
  apply List.all_eq_true.mpr
  intro l hl
  have vIn : l.1 ∈ (pad cap f).vars := CNF.mem_vars.mpr ⟨c, hc, l.2, by simpa using hl⟩
  exact decide_eq_true (pad_degrees cap f shape l.1 vIn)

theorem anchored_fixed_below (cap limit : Nat) (allowed : limit ≤ cap) (f : CNF Nat) :
    AnchorCoreReduction.step limit (pad cap f) = pad cap f := by
  unfold AnchorCoreReduction.step
  have none : (AnchorCoreReduction.pairs (pad cap f)).findSome?
      (AnchorCoreReduction.tryPair limit (pad cap f)) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro p hp
    have many := pair_scope cap f p hp
    have tooBig : ¬ (AnchorCoreReduction.core (pad cap f) p).vars.dedup.length ≤ limit := by
      unfold fenceSize at many
      omega
    simp [AnchorCoreReduction.tryPair, GuardedCoreProjection.proposal, tooBig]
  rw [none]
  rfl

theorem anchored_fixed (cap : Nat) (f : CNF Nat) : AnchorCoreReduction.step cap (pad cap f) = pad cap f :=
  anchored_fixed_below cap cap le_rfl f

theorem degree_fixed_below (cap limit : Nat) (allowed : limit ≤ cap) (f : CNF Nat) (shape : DistinctThree f) :
    GuardedCoreProjection.step limit (pad cap f) = pad cap f := by
  have many := full_scope cap f
  have tooBig : ¬ (pad cap f).vars.dedup.length ≤ limit := by
    unfold fenceSize at many
    omega
  simp [GuardedCoreProjection.step, GuardedCoreProjection.attempt, degree_selects_all cap f shape,
    GuardedCoreProjection.proposal, tooBig]

theorem degree_fixed (cap : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    GuardedCoreProjection.step cap (pad cap f) = pad cap f :=
  degree_fixed_below cap cap le_rfl f shape

theorem affine_fixed (cap : Nat) (f : CNF Nat) (shape : DistinctThree f) :
    (MixedAffineProjection.transform (SupportBlindReduction.finiteView (pad cap f))).constraints =
      ⟨[], SupportBlindReduction.finiteView (pad cap f)⟩ :=
  SupportBlindReduction.projection_fixed_of_distinct _
    (SupportBlindReduction.finiteView_shape _ (pad_shape cap f shape))

end ScopePadding

#print axioms ScopePadding.single_scope
#print axioms ScopePadding.pair_scope
#print axioms ScopePadding.degree_selects_all
#print axioms ScopePadding.anchored_fixed
#print axioms ScopePadding.degree_fixed
#print axioms ScopePadding.affine_fixed
