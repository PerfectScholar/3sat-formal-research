import ResidualBorrowedCoverSharedNeighborhoodNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

theorem disagrees_comm (table : Rows) (a b : Job) :
    disagrees table a b = disagrees table b a := by
  unfold disagrees clash
  rw [bne_comm (a := leftKey a) (b := leftKey b), bne_comm (a := rightKey a) (b := rightKey b),
    Bool.or_comm]

def outside (live : List Job) (p : Profile) : List Job :=
  live.filter fun j => !p.contains j

def missing (count : Nat) (live : List Job) (ns : Notes) : List Profile :=
  (profiles ns).filter fun p => !reaches count (outside live p)

def cut (table : Rows) (count : Nat) (live : List Job) : List Job :=
  let ps := notes table live
  let bad := missing count live ps
  (ps.filter fun item => !bad.contains item.2).map Prod.fst

def close (table : Rows) (count : Nat) (live : List Job) : List Job :=
  (cut table count)^[live.length] live

private theorem neighbor_iff {table : Rows} {live : List Job} {a b : Job} :
    b ∈ neighbors table live a ↔ b ∈ live ∧ disagrees table a b = true :=
  List.mem_filter

theorem outside_exact {live p : List Job} {j : Job} :
    j ∈ outside live p ↔ j ∈ live ∧ j ∉ p := by
  simp [outside]

def Avoids (table : Rows) (a : Job) (selected : List Job) : Prop :=
  ∀ b ∈ selected, disagrees table a b = false

theorem outside_matching_exact {left : List Clause'} {table : Rows} {live : List Job} {a : Job}
    (scope : InScope left live) :
    reaches left.length (outside live (neighbors table live a)) = true ↔
      ∃ selected, Full left live selected ∧ Avoids table a selected := by
  rw [reaches_exact (fun j hj => scope j (outside_exact.mp hj).1)]
  constructor
  · rintro ⟨selected, full⟩
    exact ⟨selected, ⟨fun _ h => (outside_exact.mp (full.available h)).1,
      full.leftUnique, full.rightUnique, full.count⟩, fun j hj =>
        Bool.eq_false_of_not_eq_true fun bad => let hit := outside_exact.mp (full.available hj)
          hit.2 (neighbor_iff.mpr ⟨hit.1, bad⟩)⟩
  · rintro ⟨selected, full, away⟩
    exact ⟨selected, ⟨fun j hj => outside_exact.mpr ⟨full.available hj, fun bad =>
      Bool.false_ne_true ((away j hj).symm.trans (neighbor_iff.mp bad).2)⟩,
      full.leftUnique, full.rightUnique, full.count⟩⟩

private theorem cut_eq_filter (table : Rows) (count : Nat) (live : List Job) :
    cut table count live = live.filter (fun j => !(missing count live (notes table live)).contains
      (neighbors table live j)) := by
  simp only [cut, notes, List.filter_map, List.map_map, Function.comp_def, List.map_id']

theorem cut_keeps {table : Rows} {count : Nat} {live : List Job} {a : Job} :
    a ∈ cut table count live ↔ a ∈ live ∧
      (neighbors table live a = [] ∨ reaches count (outside live (neighbors table live a)) = true) := by
  rw [cut_eq_filter, List.mem_filter]
  constructor
  · rintro ⟨liveA, away⟩
    refine ⟨liveA, ?_⟩
    by_cases empty : neighbors table live a = []
    · exact Or.inl empty
    · refine Or.inr (Bool.eq_true_of_not_eq_false fun gone => ?_)
      have hp := profile_inventory.mpr ⟨a, liveA, rfl, empty⟩
      have used : neighbors table live a ∈ missing count live (notes table live) :=
        List.mem_filter.mpr ⟨hp, by simp [gone]⟩
      simp [used] at away
  · rintro ⟨liveA, good⟩
    refine ⟨liveA, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
    intro used
    have pair := List.mem_filter.mp used
    rcases good with empty | enough
    · obtain ⟨_, _, _, nonempty⟩ := profile_inventory.mp pair.1
      exact nonempty empty
    · have rejects := pair.2
      simp [enough] at rejects

theorem cut_sublist (table : Rows) (count : Nat) (live : List Job) :
    (cut table count live).Sublist live := by
  rw [cut_eq_filter]
  exact List.filter_sublist

theorem cut_preserves {left : List Clause'} {table : Rows} {live selected : List Job}
    (scope : InScope left live) (full : Full left live selected) (safe : Safe table selected) :
    Full left (cut table left.length live) selected := by
  refine ⟨?_, full.leftUnique, full.rightUnique, full.count⟩
  intro a ha
  refine cut_keeps.mpr ⟨full.available ha, Or.inr ((outside_matching_exact scope).mpr ⟨selected, full, ?_⟩)⟩
  intro b hb
  apply Bool.eq_false_of_not_eq_true
  intro bad
  have both := Bool.and_eq_true_iff.mp bad
  exact Bool.false_ne_true ((safe a ha b hb (bne_iff_ne.mp (Bool.and_eq_true_iff.mp both.1).1)).symm.trans both.2)

theorem cut_strengthens_profile_propagation {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) :
    cut table left.length live ⊆ SharedNeighborhood.push table left.length live := by
  intro a ha
  obtain ⟨liveA, test⟩ := cut_keeps.mp ha
  refine List.mem_filter.mpr ⟨liveA, ?_⟩
  simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
  intro blocked
  obtain ⟨p, hp, member⟩ := List.mem_flatten.mp blocked
  have required := List.mem_filter.mp hp
  obtain ⟨b, liveB, eq, _⟩ := profile_inventory.mp required.1
  have rev : b ∈ neighbors table live a := neighbor_iff.mpr ⟨liveB,
    (disagrees_comm table b a) ▸ (neighbor_iff.mp (eq ▸ member)).2⟩
  rcases test with empty | enough
  · simp [empty] at rev
  · obtain ⟨xs, full, away⟩ := (outside_matching_exact scope).mp enough
    obtain ⟨x, hx, image⟩ := (unavoidable_exact scope).mp required.2 xs full
    have conflict := (neighbor_iff.mp (image ▸ member)).2
    exact Bool.false_ne_true ((away x hx).symm.trans ((disagrees_comm table x a) ▸ conflict))

theorem iterate_cut_sublist (table : Rows) (count : Nat) (live : List Job) (k : Nat) :
    ((cut table count)^[k] live).Sublist live := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (cut_sublist ..).trans ih

theorem close_preserves {left : List Clause'} {table : Rows} {live selected : List Job}
    (scope : InScope left live) (full : Full left live selected) (safe : Safe table selected) :
    Full left (close table left.length live) selected := by
  have step (k : Nat) : Full left ((cut table left.length)^[k] live) selected := by
    induction k with
    | zero => exact full
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact cut_preserves (fun j hj => scope j ((iterate_cut_sublist table left.length live n).subset hj)) ih safe
  exact step live.length

private theorem cut_stable_at (table : Rows) (count : Nat) (live : List Job) (k : Nat)
    (enough : live.length ≤ k) :
    cut table count ((cut table count)^[k] live) = (cut table count)^[k] live := by
  induction k generalizing live with
  | zero =>
    have empty : live = [] := List.length_eq_zero_iff.mp (by omega)
    simp [cut, notes, empty]
  | succ n ih =>
    by_cases fixed : cut table count live = live
    · simpa [Function.iterate_fixed fixed] using fixed
    · have contract : (cut table count live).length < live.length :=
        Nat.lt_of_not_ge fun h => fixed ((cut_sublist ..).eq_of_length_le h)
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem close_fixed (table : Rows) (count : Nat) (live : List Job) :
    cut table count (close table count live) = close table count live :=
  cut_stable_at table count live live.length le_rfl

theorem fixed_columns_exact {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) (fixed : cut table left.length live = live) :
    ∀ a ∈ live, neighbors table live a ≠ [] →
      ∃ selected, Full left live selected ∧ Avoids table a selected := by
  intro a ha nonempty
  have kept := cut_keeps.mp (fixed.symm ▸ ha)
  exact (outside_matching_exact scope).mp (kept.2.resolve_left nonempty)

def SupportedByNeighborhoods (left : List Clause') (table : Rows) (live : List Job) : Prop :=
  (∃ selected, Full left live selected) ∧
    ∀ a ∈ live, ∃ selected, Full left live selected ∧ Avoids table a selected

theorem close_supports_if_matchable {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live)
    (matchable : ∃ selected, Full left (close table left.length live) selected) :
    SupportedByNeighborhoods left table (close table left.length live) := by
  refine ⟨matchable, ?_⟩
  intro a ha
  by_cases empty : neighbors table (close table left.length live) a = []
  · obtain ⟨selected, full⟩ := matchable
    refine ⟨selected, full, fun b hb => Bool.eq_false_of_not_eq_true ?_⟩
    intro bad
    have neighbor := neighbor_iff.mpr ⟨full.available hb, bad⟩
    simp [empty] at neighbor
  · exact fixed_columns_exact
      (fun j hj => scope j ((iterate_cut_sublist table left.length live live.length).subset hj))
      (close_fixed ..) a ha empty

theorem close_contains_every_supported {left : List Clause'} {table : Rows} {live sub : List Job}
    (scope : InScope left live) (included : sub ⊆ live)
    (supported : SupportedByNeighborhoods left table sub) :
    sub ⊆ close table left.length live := by
  have keep (k : Nat) : sub ⊆ (cut table left.length)^[k] live := by
    induction k with
    | zero => exact included
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      intro a ha
      obtain ⟨selected, full, away⟩ := supported.2 a ha
      refine cut_keeps.mpr ⟨ih ha, Or.inr ?_⟩
      apply (outside_matching_exact (fun j hj => scope j
        ((iterate_cut_sublist table left.length live n).subset hj))).mpr
      exact ⟨selected, ⟨fun _ hj => ih (full.available hj), full.leftUnique, full.rightUnique,
        full.count⟩, away⟩
  exact keep live.length

theorem close_matchable_iff {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) :
    (∃ selected, Full left (close table left.length live) selected) ↔
    ∃ sub ⊆ live, SupportedByNeighborhoods left table sub := by
  constructor
  · intro matchable
    exact ⟨_, (iterate_cut_sublist table left.length live live.length).subset,
      close_supports_if_matchable scope matchable⟩
  · rintro ⟨sub, included, supported⟩
    have stays := close_contains_every_supported scope included supported
    obtain ⟨selected, full⟩ := supported.1
    exact ⟨selected, ⟨fun _ hj => stays (full.available hj), full.leftUnique, full.rightUnique, full.count⟩⟩

#print axioms outside_matching_exact
#print axioms cut_preserves
#print axioms cut_strengthens_profile_propagation
#print axioms close_preserves
#print axioms close_fixed
#print axioms fixed_columns_exact
#print axioms close_contains_every_supported
#print axioms close_matchable_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut
