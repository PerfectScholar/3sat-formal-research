import ResidualBorrowedCoverMatchingRegionsSolver
import ResidualBorrowedCoverMatchingRegionsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1250000

abbrev Profile := List Job
abbrev Notes := List (Job × Profile)

def neighbors (table : Rows) (live : List Job) (a : Job) : Profile :=
  live.filter (disagrees table a)

def notes (table : Rows) (live : List Job) : Notes := live.map fun a => (a,neighbors table live a)

def profiles (ns : Notes) : List Profile := ((ns.map Prod.snd).filter (fun p => !p.isEmpty)).dedup

def avoid (ns : Notes) (p : Profile) : List Job := (ns.filter fun n => n.2 != p).map Prod.fst

def unavoidable (count : Nat) (ns : Notes) (p : Profile) : Bool := !reaches count (avoid ns p)

def forbidden (count : Nat) (ns : Notes) : List Job :=
  ((profiles ns).filter (unavoidable count ns)).flatten

def push (table : Rows) (count : Nat) (live : List Job) : List Job :=
  let denied := forbidden count (notes table live)
  live.filter fun a => !denied.contains a

def settle (table : Rows) (count : Nat) (live : List Job) : List Job :=
  (push table count)^[live.length] live

def quiet (table : Rows) (live : List Job) : List Job :=
  live.filter fun a => (neighbors table live a).isEmpty

private theorem neighbors_iff {table : Rows} {live : List Job} {a b : Job} :
    b ∈ neighbors table live a ↔ b ∈ live ∧ disagrees table a b = true :=
  List.mem_filter

theorem profile_eq_iff {table : Rows} {live : List Job} {a b : Job} :
    neighbors table live a = neighbors table live b ↔
      ∀ j ∈ live,disagrees table a j = disagrees table b j := by
  constructor
  · intro same j hj
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun ha => (neighbors_iff.mp (same ▸ neighbors_iff.mpr ⟨hj,ha⟩)).2,
      fun hb => (neighbors_iff.mp (same.symm ▸ neighbors_iff.mpr ⟨hj,hb⟩)).2⟩
  · intro agree
    exact List.filter_congr agree

theorem profiles_coarsen {table : Rows} {live reduced : List Job} {a b : Job} (sub : reduced ⊆ live)
    (same : neighbors table live a = neighbors table live b) :
    neighbors table reduced a = neighbors table reduced b :=
  profile_eq_iff.mpr fun j hj => profile_eq_iff.mp same j (sub hj)

theorem profile_inventory {table : Rows} {live : List Job} {p : Profile} :
    p ∈ profiles (notes table live) ↔ ∃ a ∈ live, p = neighbors table live a ∧ p ≠ [] := by
  simp only [profiles,notes,List.mem_dedup,List.mem_filter,List.map_map,Function.comp_apply,List.mem_map,
    Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨⟨a,ha,rfl⟩,some⟩
    exact ⟨a,ha,rfl,some⟩
  · rintro ⟨a,ha,rfl,some⟩
    exact ⟨⟨a,ha,rfl⟩,some⟩

theorem avoid_exact {table : Rows} {live : List Job} {p : Profile} {a : Job} :
    a ∈ avoid (notes table live) p ↔ a ∈ live ∧ neighbors table live a ≠ p := by
  constructor
  · intro kept
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp kept
    obtain ⟨used,off⟩ := List.mem_filter.mp hn
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp used
    exact ⟨hb,bne_iff_ne.mp off⟩
  · rintro ⟨ha,off⟩
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨List.mem_map_of_mem ha,bne_iff_ne.mpr off⟩,rfl⟩

def Uses (table : Rows) (live selected : List Job) (p : Profile) : Prop :=
  ∃ a ∈ selected,neighbors table live a = p

theorem unavoidable_exact {left : List Clause'} {table : Rows} {live : List Job} {p : Profile}
    (scope : InScope left live) :
    unavoidable left.length (notes table live) p = true ↔
      ∀ ps,Full left live ps → Uses table live ps p := by
  classical
  have scope' : InScope left (avoid (notes table live) p) :=
    fun a ha => scope a (avoid_exact.mp ha).1
  constructor
  · intro forced ps full
    by_contra missing
    have survives : Full left (avoid (notes table live) p) ps := by
      refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
      intro a ha
      exact avoid_exact.mpr ⟨full.available ha,fun eq => missing ⟨a,ha,eq⟩⟩
    have yes := (reaches_exact scope').mpr ⟨ps,survives⟩
    simp [unavoidable,yes] at forced
  · intro still
    apply Bool.eq_true_of_not_eq_false
    intro omitted
    have yes : reaches left.length (avoid (notes table live) p) = true := by
      simpa [unavoidable] using omitted
    obtain ⟨ps,there⟩ := (reaches_exact scope').mp yes
    have original : Full left live ps :=
      ⟨fun _ h => (avoid_exact.mp (there.available h)).1,there.leftUnique,there.rightUnique,there.count⟩
    obtain ⟨a,ha,eq⟩ := still ps original
    exact (avoid_exact.mp (there.available ha)).2 eq

theorem unavoidable_survives_refinement {left : List Clause'} {table : Rows}
    {live reduced : List Job} {a : Job} (scope : InScope left live) (sub : reduced ⊆ live)
    (had : unavoidable left.length (notes table live) (neighbors table live a) = true) :
    unavoidable left.length (notes table reduced) (neighbors table reduced a) = true := by
  apply (unavoidable_exact (fun j hj => scope j (sub hj))).mpr
  intro ps full
  have again : Full left live ps :=
    ⟨fun _ h => sub (full.available h),full.leftUnique,full.rightUnique,full.count⟩
  obtain ⟨v,hv,same⟩ := (unavoidable_exact scope).mp had ps again
  exact ⟨v,hv,profiles_coarsen sub same⟩

private theorem not_banned_of_model {left : List Clause'} {table : Rows} {live ps : List Job}
    (scope : InScope left live) (full : Full left live ps) (safe : Safe table ps)
    {a : Job} (used : a ∈ ps) :
    a ∉ forbidden left.length (notes table live) := by
  intro cut
  obtain ⟨p,whose,ha⟩ := List.mem_flatten.mp cut
  have decisive := (List.mem_filter.mp whose).2
  obtain ⟨j,hj,found⟩ := (unavoidable_exact scope).mp decisive ps full
  have conflict := (neighbors_iff.mp (found.symm ▸ ha)).2
  have clash : clash table j.1 a.1 = true := (Bool.and_eq_true_iff.mp conflict).2
  have diff : leftKey j ≠ leftKey a :=
    bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp conflict).1).1
  exact Bool.false_ne_true ((safe j hj a used diff).symm.trans clash)

theorem push_preserves {left : List Clause'} {table : Rows} {live ps : List Job}
    (scope : InScope left live) (full : Full left live ps) (safe : Safe table ps) :
    Full left (push table left.length live) ps := by
  refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
  intro a ha
  exact List.mem_filter.mpr ⟨full.available ha,by simp [not_banned_of_model scope full safe ha]⟩

theorem push_sublist (table : Rows) (count : Nat) (live : List Job) :
    (push table count live).Sublist live := List.filter_sublist

theorem iterate_sublist (table : Rows) (count : Nat) (live : List Job) (k : Nat) :
    ((push table count)^[k] live).Sublist live := by
  induction k with
  | zero => exact List.Sublist.refl _
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (push_sublist ..).trans ih

theorem settle_preserves {left : List Clause'} {table : Rows} {live ps : List Job}
    (scope : InScope left live) (full : Full left live ps) (safe : Safe table ps) :
    Full left (settle table left.length live) ps := by
  have loops (k : Nat) : Full left ((push table left.length)^[k] live) ps := by
    induction k with
    | zero => exact full
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact push_preserves (fun j hj => scope j ((iterate_sublist table left.length live n).subset hj)) ih safe
  exact loops live.length

private theorem stable_at (table : Rows) (count : Nat) (live : List Job) (fuel : Nat)
    (enough : live.length ≤ fuel) :
    push table count ((push table count)^[fuel] live) = (push table count)^[fuel] live := by
  induction fuel generalizing live with
  | zero =>
    have empty : live = [] := List.length_eq_zero_iff.mp (by omega)
    simp [push,empty]
  | succ k ih =>
    by_cases fixed : push table count live = live
    · simpa [Function.iterate_fixed fixed] using fixed
    · have fewer : (push table count live).length < live.length :=
        Nat.lt_of_not_ge fun h => fixed ((push_sublist ..).eq_of_length_le h)
      rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem settle_fixed (table : Rows) (count : Nat) (live : List Job) :
    push table count (settle table count live) = settle table count live :=
  stable_at table count live live.length le_rfl

theorem fixed_has_no_required_profile {table : Rows} {live : List Job} {count : Nat}
    (fixed : push table count live = live) {p : Profile} (hp : p ∈ profiles (notes table live)) :
    unavoidable count (notes table live) p = false := by
  apply Bool.eq_false_of_not_eq_true
  intro necessary
  obtain ⟨a,_,rfl,nonempty⟩ := profile_inventory.mp hp
  obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ nonempty
  have inLive := (neighbors_iff.mp hj).1
  have removed : j ∈ forbidden count (notes table live) :=
    List.mem_flatten.mpr ⟨_,List.mem_filter.mpr ⟨hp,necessary⟩,hj⟩
  have kept := (List.mem_filter.mp (fixed.symm ▸ inLive)).2
  simp [removed] at kept

def HasLeast (left : List Clause') (table : Rows) (live : List Job) : Prop :=
  ∃ ps, Full left live ps ∧ ∀ p ∈ profiles (notes table live), Uses table live ps p →
    ∀ qs,Full left live qs → Uses table live qs p

theorem certified_least_iff {left : List Clause'} {table : Rows} {live : List Job}
    (scope : InScope left live) (fixed : push table left.length live = live) :
    reaches left.length (quiet table live) = true ↔ HasLeast left table live := by
  have scope' : InScope left (quiet table live) := fun j hj => scope j (List.mem_filter.mp hj).1
  constructor
  · intro yes
    obtain ⟨ps,hps⟩ := (reaches_exact scope').mp yes
    refine ⟨ps,⟨fun _ h => (List.mem_filter.mp (hps.available h)).1,hps.leftUnique,hps.rightUnique,hps.count⟩,?_⟩
    intro p hp used
    obtain ⟨j,hj,image⟩ := used
    have empty : neighbors table live j = [] := List.isEmpty_iff.mp (List.mem_filter.mp (hps.available hj)).2
    obtain ⟨_,_,_,notEmpty⟩ := profile_inventory.mp hp
    exact (notEmpty (image.symm.trans empty)).elim
  · rintro ⟨ps,hps,least⟩
    apply (reaches_exact scope').mpr
    refine ⟨ps,⟨?_,hps.leftUnique,hps.rightUnique,hps.count⟩⟩
    intro j hj
    refine List.mem_filter.mpr ⟨hps.available hj,List.isEmpty_iff.mpr ?_⟩
    by_contra off
    have present := profile_inventory.mpr ⟨j,hps.available hj,rfl,off⟩
    have forced := (unavoidable_exact scope).mpr (least _ present ⟨j,hj,rfl⟩)
    exact Bool.false_ne_true ((fixed_has_no_required_profile fixed present).symm.trans forced)

theorem quiet_match_is_safe {left : List Clause'} {table : Rows} {live ps : List Job}
    (full : Full left (quiet table live) ps) : Safe table ps := by
  intro a ha b hb apart
  apply Bool.eq_false_of_not_eq_true
  intro clashes
  have different : rightKey a ≠ rightKey b := fun eq =>
    apart (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb eq))
  have bad : disagrees table a b = true := by
    simp [disagrees,apart,different,clashes]
  have bIn := (List.mem_filter.mp (full.available hb)).1
  have aClean := List.isEmpty_iff.mp (List.mem_filter.mp (full.available ha)).2
  have conflict := neighbors_iff.mpr ⟨bIn,bad⟩
  simp [aClean] at conflict

theorem profile_queries_bound (ns : Notes) : (profiles ns).Nodup ∧ (profiles ns).length ≤ ns.length := by
  have filtered : ((ns.map Prod.snd).filter (fun p => !p.isEmpty)).length ≤ (ns.map Prod.snd).length :=
    List.filter_sublist.length_le
  exact ⟨List.nodup_dedup _,(List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using filtered)⟩

#print axioms profile_queries_bound
#print axioms profile_eq_iff
#print axioms profiles_coarsen
#print axioms unavoidable_exact
#print axioms unavoidable_survives_refinement
#print axioms settle_preserves
#print axioms settle_fixed
#print axioms certified_least_iff
#print axioms quiet_match_is_safe

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood
