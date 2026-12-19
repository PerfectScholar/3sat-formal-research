import ResidualColourTwoPortBounded
import ResidualColourLargeGirthPaddingFaces

namespace CanonicalResidual.ColourApexFold.TwoPortProjection

set_option maxRecDepth 10000

theorem project_strict {cap : Nat} {p : Proposal} {g : Graph} (h : project cap p = some (some g)) :
    g.1.length < p.1.1.length := by
  rw [project_eq] at h
  split at h
  · rename_i eligible
    obtain ⟨bounds,checked⟩ := Bool.and_eq_true_iff.mp eligible
    have closed := (closedCheck_exact p).mp checked
    have nonempty := (Bool.and_eq_true_iff.mp bounds).1
    have strict : (exterior p.1 p.2.2).1.length < p.1.1.length := by
      apply List.length_filter_lt_length_iff_exists.mpr
      have present : ∃ x : Nat, x ∈ p.2.2 := by
        generalize hr : p.2.2 = r at nonempty
        cases r with
        | nil => contradiction
        | cons x xs => exact ⟨x,List.mem_cons_self⟩
      obtain ⟨x,hx⟩ := present
      exact ⟨x,closed.contained hx,by simpa using hx⟩
    cases hs : phaseCheck cap (p,true) <;> cases hd : phaseCheck cap (p,false) <;> simp [rewrite,hs,hd] at h
    · subst g
      exact strict
    · subst g
      exact lt_of_le_of_lt (List.length_filter_le _ _) strict
    · subst g
      exact strict
  · contradiction

private def equalityRegion : Proposal :=
  (([0,1,2,3],[(0,2),(0,3),(1,2),(1,3),(2,3)]),(0,1),[2,3])

private def leakingRegion : Proposal :=
  (([0,1,2,3,4],(3,4) :: equalityRegion.1.2),(0,1),[2,3])

private def opposedRegion : Proposal :=
  ((equalityRegion.1.1,(0,1) :: equalityRegion.1.2),(0,1),[2,3])

theorem equality_reduces : project 2 equalityRegion = some (some ([0],[])) := by decide +kernel

theorem equality_rejected_with_leak : project 2 leakingRegion = none := by decide +kernel

theorem equality_with_opposite_edge_refutes : project 2 opposedRegion = some none := by decide +kernel

theorem equality_above_budget : project 1 equalityRegion = none := by decide +kernel

private def source : Graph := ([0,1],[(0,1)])

private def tile : Proposal :=
  (LargeGirthPadding.pad source,(0,1),LargeGirthPadding.names source 0)

private theorem tile_source_scope : SquareParityPadding.Scoped source := by
  intro e used
  have eq := List.mem_singleton.mp used
  subst e
  decide

private theorem tile_inside : interior tile.1 tile.2.1 tile.2.2 = tile.1 := by decide +kernel

private theorem tile_test : eligibleRegion 21 tile = true := by decide +kernel

theorem single_tile_exact_phase (same : Bool) : Phase tile.1 tile.2.1 tile.2.2 same ↔ same = false := by
  unfold Phase
  rw [tile_inside]
  constructor
  · rintro ⟨paint,fit,first,last⟩
    cases same
    · rfl
    · exfalso
      have sourceFit := LargeGirthPadding.pad_restrict tile_source_scope fit
      exact sourceFit 0 (by decide) 1 (by decide) (by decide) (first.trans last.symm)
  · rintro rfl
    let paint (x : Nat) : Fin 3 := if x = 0 then 0 else 1
    have sourceFit : Proper source paint := by
      intro x _ y _ edge
      rcases adjacent_iff.mp edge with h | h
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        decide
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp h)
        decide
    obtain ⟨f,fit,agrees⟩ := (LargeGirthPadding.pad_models_exact tile_source_scope paint).mp sourceFit
    exact ⟨f,fit,agrees 0 (by decide),agrees 1 (by decide)⟩

theorem single_tile_collapses : project 21 tile = some (some source) := by
  have checked := (Bool.and_eq_true_iff.mp tile_test).2
  have closed := (closedCheck_exact tile).mp checked
  have small : tile.2.2.length ≤ 21 := by decide
  have noEqual : phaseCheck 21 (tile,true) = false := by
    apply Bool.eq_false_iff.mpr
    intro impossible
    have h := (phaseCheck_exact closed small true).mp impossible
    cases (single_tile_exact_phase true).mp h
  have hasDifferent : phaseCheck 21 (tile,false) = true :=
    (phaseCheck_exact closed small false).mpr ((single_tile_exact_phase false).mpr rfl)
  rw [project_eq,ite_eq_left tile_test,noEqual,hasDifferent]
  change some (some (PairQuotient.normalize (PairQuotient.addEdge (exterior tile.1 tile.2.2) tile.2.1))) = _
  decide +kernel

theorem single_tile_normalized_fixed :
    OrientationFeedback.run (PairQuotient.normalize tile.1) = some (PairQuotient.normalize tile.1) :=
  LargeGirthPadding.normalized_fixed tile_source_scope (by
    intro e used
    have eq := List.mem_singleton.mp used
    subst e
    decide)

end CanonicalResidual.ColourApexFold.TwoPortProjection
