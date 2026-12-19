import PaddedScopeFixed

/-! The scope obstruction survives sign changes and extra rows on the same names. -/
namespace ScopePadding

open Cslib.Logic.PL Finset DistinctSupports SupportBlindRecovery

/-- Every original support is represented and every new row uses existing names. -/
structure RetainsIncidence (original modified : CNF Nat) : Prop where
  support_covered : ∀ c ∈ original, ∃ d ∈ modified, support d = support c
  names_included : modified.vars ⊆ original.vars

theorem RetainsIncidence.names_eq {f g : CNF Nat} (retains : RetainsIncidence f g) (v : Nat) :
    v ∈ g.vars ↔ v ∈ f.vars := by
  refine ⟨fun used => retains.names_included used, fun used => ?_⟩
  obtain ⟨c, hc, sign, lit⟩ := CNF.mem_vars.mp used
  obtain ⟨d, hd, same⟩ := retains.support_covered c hc
  have original : v ∈ support c := support_mem.mpr ⟨(v, sign), lit, rfl⟩
  obtain ⟨⟨w, s⟩, present, rfl⟩ := support_mem.mp (same.symm ▸ original : v ∈ support d)
  exact CNF.mem_vars.mpr ⟨d, hd, s, present⟩

/-- Even if the selector uses many anchors, including a single entire incident
    neighborhood already forces it to contain the fence. -/
theorem retained_selection_scope (cap : Nat) (f g : CNF Nat)
    (retains : RetainsIncidence (pad cap f) g) (select : Clause Nat → Bool) {v : Nat}
    (used : v ∈ g.vars) (includes : ∀ c ∈ g, touches v c = true → select c = true) :
    fenceSize cap ≤ (CNF.vars (g.filter select)).dedup.length := by
  have contained : Finset.range (fenceSize cap) ⊆ (CNF.vars (g.filter select)).toFinset := by
    intro i member
    obtain ⟨c, hc, hit, lit⟩ := incident_aux cap f v (retains.names_included used) i
      (Finset.mem_range.mp member)
    obtain ⟨d, hd, same⟩ := retains.support_covered c hc
    have touchesD := (touches_iff v d).mpr (same.symm ▸ (touches_iff v c).mp hit)
    have original : i ∈ support c := support_mem.mpr ⟨(i, true), lit, rfl⟩
    obtain ⟨⟨w, sign⟩, present, rfl⟩ := support_mem.mp (same.symm ▸ original : i ∈ support d)
    exact List.mem_toFinset.mpr <| CNF.mem_vars.mpr
      ⟨d, List.mem_filter.mpr ⟨hd, includes d hd touchesD⟩, sign, present⟩
  simpa only [Finset.card_range, List.card_toFinset] using Finset.card_le_card contained

theorem retained_anchor_fixed (cap limit : Nat) (allowed : limit ≤ cap) (f g : CNF Nat)
    (retains : RetainsIncidence (pad cap f) g) : AnchorCoreReduction.step limit g = g := by
  unfold AnchorCoreReduction.step
  have none : (AnchorCoreReduction.pairs g).findSome? (AnchorCoreReduction.tryPair limit g) = none := by
    apply List.findSome?_eq_none_iff.mpr
    intro p hp
    obtain ⟨c, hc, inRow⟩ := List.mem_flatMap.mp hp
    obtain ⟨l, hl, inRight⟩ := List.mem_flatMap.mp inRow
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp inRight
    have used : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
    have large := retained_selection_scope cap f g retains (AnchorCoreReduction.hit (l.1, r.1)) used
      (fun d _ hit => by simp [AnchorCoreReduction.hit, hit])
    have tooBig : ¬ (AnchorCoreReduction.core g (l.1, r.1)).vars.dedup.length ≤ limit := by
      change ¬ (CNF.vars (g.filter (AnchorCoreReduction.hit (l.1, r.1)))).dedup.length ≤ limit
      unfold fenceSize at large
      omega
    simp [AnchorCoreReduction.tryPair, GuardedCoreProjection.proposal, tooBig]
  rw [none]
  rfl

theorem retained_degree_fixed (cap limit : Nat) (allowed : limit ≤ cap) (f g : CNF Nat)
    (retains : RetainsIncidence (pad cap f) g) (width : ∀ c ∈ g, c.length ≤ 3) :
    GuardedCoreProjection.step limit g = g := by
  have all : findPins g = g := by
    apply List.filter_eq_self.mpr
    intro c hc
    apply List.all_eq_true.mpr
    intro l hl
    have used : l.1 ∈ g.vars := CNF.mem_vars.mpr ⟨c, hc, l.2, hl⟩
    have large := retained_selection_scope cap f g retains (touches l.1) used (fun _ _ h => h)
    have bound := CNF.numVars_le_mul_length (φ := g.filter (touches l.1)) (k := 3)
      (fun d hd => width d (List.mem_filter.mp hd).1)
    rw [CNF.numVars, List.card_toFinset] at bound
    change _ ≤ 3 * degree g l.1 at bound
    unfold fenceSize at large
    exact decide_eq_true (show 4 ≤ degree g l.1 by omega)
  have sourceHub : 0 ∈ (pad cap f).vars := (hub_pure cap f).1
  have used := (retains.names_eq 0).mpr sourceHub
  have large := retained_selection_scope cap f g retains (fun _ => true) used (by simp)
  simp only [List.filter_true] at large
  have tooBig : ¬ g.vars.dedup.length ≤ limit := by
    unfold fenceSize at large
    omega
  simp [GuardedCoreProjection.step, GuardedCoreProjection.attempt, all,
    GuardedCoreProjection.proposal, tooBig]

end ScopePadding

#print axioms ScopePadding.retained_selection_scope
#print axioms ScopePadding.retained_anchor_fixed
#print axioms ScopePadding.retained_degree_fixed
