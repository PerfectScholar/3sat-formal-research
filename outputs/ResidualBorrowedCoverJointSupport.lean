import ResidualBorrowedCoverSupportedRekeyNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (aliases lookup)

set_option maxRecDepth 19500
set_option maxHeartbeats 1300000

abbrev Detail := Record × (Job × Job)

def trimmed (table : Rows) (live : List Job) (a b : Job) : List Job :=
  live.filter fun j => !disagrees table a j && !disagrees table b j

def jointlySupports (table : Rows) (count : Nat) (live : List Job) (a b : Job) : Bool :=
  coSupports count (trimmed table live a b) (a.2,b.2)

theorem trimmed_iff {table : Rows} {live : List Job} {a b j : Job} :
    j ∈ trimmed table live a b ↔ j ∈ live ∧
      disagrees table a j = false ∧ disagrees table b j = false := by
  simp [trimmed,Bool.and_eq_true]

theorem jointly_supports_exact {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live) {a b : Job}
    (keepA : a ∈ trimmed table live a b) (keepB : b ∈ trimmed table live a b)
    (cross : leftKey a ≠ leftKey b) :
    jointlySupports table left.length live a b = true ↔
      ∃ xs, Full left live xs ∧ a ∈ xs ∧ b ∈ xs ∧ Avoids table a xs ∧ Avoids table b xs := by
  rw [jointlySupports,co_supports_exact unique (fun j hj => scope j (trimmed_iff.mp hj).1) keepA keepB cross]
  constructor
  · rintro ⟨xs,full,ha,hb⟩
    refine ⟨xs,⟨fun j hj => (trimmed_iff.mp (full.available hj)).1,full.leftUnique,full.rightUnique,
      full.count⟩,ha,hb,fun j hj => (trimmed_iff.mp (full.available hj)).2.1,
      fun j hj => (trimmed_iff.mp (full.available hj)).2.2⟩
  · rintro ⟨xs,full,ha,hb,awayA,awayB⟩
    exact ⟨xs,⟨fun j hj => trimmed_iff.mpr ⟨full.available hj,awayA j hj,awayB j hj⟩,
      full.leftUnique,full.rightUnique,full.count⟩,ha,hb⟩

theorem jointly_supports_safe {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live) (full : Full left live xs) (safe : Safe table xs)
    {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs) (cross : leftKey a ≠ leftKey b) :
    jointlySupports table left.length live a b = true := by
  have clean (x : Job) (hx : x ∈ xs) : Avoids table x xs := by
    intro j hj
    apply Bool.eq_false_of_not_eq_true
    intro denied
    have both := Bool.and_eq_true_iff.mp denied
    exact Bool.false_ne_true ((safe x hx j hj (bne_iff_ne.mp (Bool.and_eq_true_iff.mp both.1).1)).symm.trans both.2)
  exact (jointly_supports_exact unique scope
    (trimmed_iff.mpr ⟨full.available ha,clean a ha a ha,clean b hb a ha⟩)
    (trimmed_iff.mpr ⟨full.available hb,clean a ha b hb,clean b hb b hb⟩) cross).mpr
    ⟨xs,full,ha,hb,clean a ha,clean b hb⟩

theorem jointly_swap (table : Rows) (count : Nat) (live : List Job) (a b : Job) :
    jointlySupports table count live a b = jointlySupports table count live b a := by
  have lists : trimmed table live a b = trimmed table live b a := by
    unfold trimmed
    exact List.filter_congr (fun j _ => Bool.and_comm ..)
  unfold jointlySupports
  rw [lists,supports_swap count (trimmed table live b a) a b]

def describe (q : Request) (p : Pair) : Option Detail :=
  (classify q p).map fun r => (r,(p.1.1,p.2.1))

def details (q : Request) : List Detail :=
  (pairs q.2.zipIdx).filterMap (describe q)

theorem details_project (q : Request) : (details q).map Prod.fst = cached q := by
  unfold details cached
  generalize pairs q.2.zipIdx = ps
  induction ps with
  | nil => rfl
  | cons p ps ih => cases h : classify q p <;> simp [describe,h,ih]

def passDetail (q : Request) (labels : Edges) (d : Detail) : Bool :=
  if d.1.2 || lookup labels d.1.1.1 != lookup labels d.1.1.2 then true
  else !jointlySupports q.1.1 q.1.2 q.2 d.2.1 d.2.2

def accepts (q : Request) (labels : Edges) (ds : List Detail) : Bool :=
  ds.all (passDetail q labels)

def classes (q : Request) : Edges := aliases (joined ((details q).map Prod.fst))

theorem detail_from_pair {table : Rows} {count : Nat} {live : List Job} {a b : Indexed}
    (ha : a ∈ live.zipIdx) (hb : b ∈ live.zipIdx) (order : a.2 < b.2) {flag : Bool}
    (known : kind table count live a.1 b.1 = some flag) :
    (((a.2,b.2),flag),(a.1,b.1)) ∈ details ((table,count),live) := by
  refine List.mem_filterMap.mpr ⟨(a,b),pairs_exact.mpr ⟨ha,hb,order⟩,?_⟩
  simp [describe,classify,known]

theorem link_from_kind {table : Rows} {count : Nat} {live : List Job} {a b : Indexed}
    (ha : a ∈ live.zipIdx) (hb : b ∈ live.zipIdx)
    (known : kind table count live a.1 b.1 = some true) :
    lookup (classes ((table,count),live)) a.2 = lookup (classes ((table,count),live)) b.2 := by
  let records := (details ((table,count),live)).map Prod.fst
  have edge {x y : Indexed} (hx : x ∈ live.zipIdx) (hy : y ∈ live.zipIdx)
      (before : x.2 < y.2) (checked : kind table count live x.1 y.1 = some true) :
      lookup (classes ((table,count),live)) x.2 = lookup (classes ((table,count),live)) y.2 := by
    have present : ((x.2,y.2),true) ∈ records :=
      List.mem_map.mpr ⟨(((x.2,y.2),true),(x.1,y.1)),detail_from_pair hx hy before checked,rfl⟩
    exact record_true_forces present
  rcases lt_trichotomy a.2 b.2 with order | eq | reverse
  · exact edge ha hb order known
  · exact congrArg (lookup (classes ((table,count),live))) eq
  · exact (edge hb ha reverse ((kind_swap table count live a.1 b.1).symm.trans known)).symm

theorem separate_supported_pair {table : Rows} {count : Nat} {live : List Job} {a b : Indexed}
    (gate : accepts ((table,count),live) (classes ((table,count),live)) (details ((table,count),live)) = true)
    (ha : a ∈ live.zipIdx) (hb : b ∈ live.zipIdx) (distinct : a ≠ b)
    (known : kind table count live a.1 b.1 = some false)
    (star : jointlySupports table count live a.1 b.1 = true) :
    lookup (classes ((table,count),live)) a.2 ≠ lookup (classes ((table,count),live)) b.2 := by
  intro eq
  rcases lt_trichotomy a.2 b.2 with order | indexEq | reverse
  · have passed := List.all_eq_true.mp gate _ (detail_from_pair ha hb order known)
    simp [passDetail,eq,star] at passed
  · exact distinct (List.inj_on_of_nodup_map (index_unique live) ha hb indexEq)
  · have passed := List.all_eq_true.mp gate _ (detail_from_pair hb ha reverse
      ((kind_swap table count live a.1 b.1).symm.trans known))
    have star' := (jointly_swap table count live a.1 b.1).symm.trans star
    simp [passDetail,eq.symm,star'] at passed

theorem prior_check_implies_acceptance {q : Request}
    (prior : checked (aliases (joined (cached q))) (cached q) = true) :
    accepts q (classes q) (details q) = true := by
  apply List.all_eq_true.mpr
  intro d hd
  have old := List.all_eq_true.mp prior d.1 (details_project q ▸ List.mem_map_of_mem hd)
  simp only [classes,details_project,passDetail,old,ite_true]

#print axioms jointly_supports_exact
#print axioms jointly_supports_safe
#print axioms details_project
#print axioms link_from_kind
#print axioms separate_supported_pair
#print axioms prior_check_implies_acceptance

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport
