import ResidualBorrowedCoverConflictFactorsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative representative_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk walk_eq)

private theorem row_key_inj : Function.Injective rowKey := by
  intro a b eq
  simpa [rowKey] using eq

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def demand (q : Query) : Request := ((q.1,q.2.1.length),q.2.2)

def supportedLinks (q : Query) : Edges :=
  ((details (demand q)).filter fun d => d.1.2).map fun d => (rowNo d.2.1,rowNo d.2.2)

def supportedLabels (q : Query) : Edges := aliases (supportedLinks q)

def supportedOwner (q : Query) (r : Nat) : Nat := lookup (supportedLabels q) r

private theorem placement_kept {q : Query} {a b : Indexed}
    (ha : a ∈ q.2.2.zipIdx) (hb : b ∈ q.2.2.zipIdx) (before : a.2 < b.2)
    (link : kind q.1 q.2.1.length q.2.2 a.1 b.1 = some true) :
    supportedOwner q (rowNo a.1) = supportedOwner q (rowNo b.1) := by
  have report : (((a.2,b.2),true),(a.1,b.1)) ∈ details (demand q) :=
    detail_from_pair ha hb before link
  have edge : (rowNo a.1,rowNo b.1) ∈ supportedLinks q :=
    List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨report,rfl⟩,rfl⟩
  exact (representative_exact ..).mpr (.single (.inl edge))

theorem required_pair_same_owner {q : Query} {x y : Job} (hx : x ∈ q.2.2) (hy : y ∈ q.2.2)
    (link : kind q.1 q.2.1.length q.2.2 x y = some true) :
    supportedOwner q (rowNo x) = supportedOwner q (rowNo y) := by
  have present (j : Job) (hj : j ∈ q.2.2) : j ∈ q.2.2.zipIdx.map Prod.fst := by
    rwa [List.zipIdx_map_fst]
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (present x hx)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp (present y hy)
  rcases lt_trichotomy a.2 b.2 with before | atSame | after
  · exact placement_kept ha hb before link
  · have eq := List.inj_on_of_nodup_map (index_unique q.2.2) ha hb atSame
    rw [eq]
  · exact (placement_kept hb ha after ((kind_swap q.1 q.2.1.length q.2.2 a.1 b.1).symm.trans link)).symm

theorem shares_same_owner {q : Query}
    (scope : InScope (q.2.1.map rowKey) q.2.2) {a b : Job} (ha : a ∈ q.2.2) (hb : b ∈ q.2.2)
    (same : rightKey a = rightKey b) :
    supportedOwner q (rowNo a) = supportedOwner q (rowNo b) := by
  by_cases cross : leftKey a = leftKey b
  · have eq := row_key_inj ((row_label scope ha).1.symm.trans (cross.trans (row_label scope hb).1))
    exact congrArg (supportedOwner q) eq
  · exact required_pair_same_owner ha hb (by simp [kind,cross,same])

theorem selected_conflict_same_owner {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {xs : List Job}
    (full : Full (q.2.1.map rowKey) q.2.2 xs) {a b : Job} (ha : a ∈ xs) (hb : b ∈ xs)
    (cross : leftKey a ≠ leftKey b) (bad : clash q.1 a.1 b.1 = true) :
    supportedOwner q (rowNo a) = supportedOwner q (rowNo b) := by
  have aLive := full.available ha
  have bLive := full.available hb
  have yes := (co_supports_exact (unique.map row_key_inj) scope aLive bLive cross).mpr ⟨xs,full,ha,hb⟩
  have support : coSupports q.2.1.length q.2.2 (a.2,b.2) = true := by simpa only [List.length_map] using yes
  have denies : blocked q.1 a b = true := blocked_iff.mpr ⟨cross,Or.inr bad⟩
  have rightApart : rightKey a ≠ rightKey b :=
    fun eq => cross (congrArg leftKey (List.inj_on_of_nodup_map full.rightUnique ha hb eq))
  exact required_pair_same_owner aLive bLive (by simp [kind,cross,rightApart,support,denies])

private theorem true_kind_blocked {table : Rows} {count : Nat} {live : List Job} {a b : Job}
    (known : kind table count live a b = some true) : blocked table a b = true := by
  unfold kind at known
  split at known
  next => cases known
  next apart =>
    have cross : leftKey a ≠ leftKey b := fun eq => apart (beq_iff_eq.mpr eq)
    split at known
    next equal => exact blocked_iff.mpr ⟨cross,Or.inl (beq_iff_eq.mp equal)⟩
    next =>
      split at known
      next => exact Option.some.inj known
      next => cases known

theorem links_visible {q : Query} : supportedLinks q ⊆ links q.1 q.2.2 := by
  intro e reached
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp reached
  obtain ⟨emitted,flag⟩ := List.mem_filter.mp hd
  obtain ⟨⟨a,b⟩,pair,described⟩ := List.mem_filterMap.mp emitted
  obtain ⟨r,classified,rfl⟩ := Option.map_eq_some_iff.mp described
  obtain ⟨v,hr,rfl⟩ := Option.map_eq_some_iff.mp classified
  obtain ⟨ha,hb,_⟩ := pairs_exact.mp pair
  have aLive : a.1 ∈ q.2.2 := by
    rw [← List.zipIdx_map_fst 0 q.2.2]
    exact List.mem_map_of_mem ha
  have bLive : b.1 ∈ q.2.2 := by
    rw [← List.zipIdx_map_fst 0 q.2.2]
    exact List.mem_map_of_mem hb
  exact link_iff.mpr ⟨a.1,aLive,b.1,bLive,rfl,rfl,
    true_kind_blocked (hr.trans (congrArg some flag))⟩

theorem refines_visible {q : Query} {r s : Nat}
    (same : supportedOwner q r = supportedOwner q s) : owner q r = owner q s := by
  have carr {a b : Nat} (used : (a,b) ∈ supportedLinks q) : owner q a = owner q b :=
    (representative_exact ..).mpr (.single (.inl (links_visible used)))
  exact walk_eq (owner q) (fun _ _ arc => arc.elim carr (fun rev => (carr rev).symm))
    ((representative_exact (supportedLinks q) r s).mp same)

private theorem exact_row_count {left : List Clause'} {jobs : List Job}
    (unique : left.Nodup) (onePerRow : (jobs.map leftKey).Nodup)
    (same : ∀ row, row ∈ jobs.map leftKey ↔ row ∈ left) :
    jobs.length = left.length := by
  have eq : (jobs.map leftKey).toFinset = left.toFinset := by
    ext row
    simp only [List.mem_toFinset,same]
  have sizes := congrArg Finset.card eq
  simpa only [List.toFinset_card_of_nodup onePerRow,List.toFinset_card_of_nodup unique,List.length_map]
    using sizes

theorem glue_supported {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {picks : Nat → List Job}
    (locals : ∀ g ∈ groups (supportedLabels q) q.2.1, Full (keysIn q (supportedLabels q) g) (jobsIn q (supportedLabels q) g) (picks g) ∧
      Safe q.1 (picks g)) :
    Full (q.2.1.map rowKey) q.2.2 ((groups (supportedLabels q) q.2.1).flatMap picks) ∧
      Safe q.1 ((groups (supportedLabels q) q.2.1).flatMap picks) := by
  let buckets := groups (supportedLabels q) q.2.1
  let total := buckets.flatMap picks
  have read {g} (hg : g ∈ buckets) {j} (hj : j ∈ picks g) : j ∈ q.2.2 ∧ supportedOwner q (rowNo j) = g := by
    have original := local_jobs_iff.mp ((locals g hg).1.available hj)
    exact ⟨original.1,(rows_in_iff.mp original.2).2⟩
  have assemble (field : Job → Clause')
      (uniqueField : ∀ g ∈ buckets, ((picks g).map field).Nodup)
      (share : ∀ a ∈ q.2.2, ∀ b ∈ q.2.2, field a = field b → supportedOwner q (rowNo a) = supportedOwner q (rowNo b)) :
      (total.map field).Nodup := by
    unfold total
    rw [List.map_flatMap]
    refine List.nodup_flatMap.mpr ⟨uniqueField,?_⟩
    apply (List.nodup_dedup _ : buckets.Nodup).imp_of_mem
    intro g h gLive hLive distinct
    apply List.disjoint_left.mpr
    intro slot inG inH
    obtain ⟨a,ha,eqA⟩ := List.mem_map.mp inG
    obtain ⟨b,hb,eqB⟩ := List.mem_map.mp inH
    obtain ⟨srcA,tagA⟩ := read gLive ha
    obtain ⟨srcB,tagB⟩ := read hLive hb
    exact distinct (tagA.symm.trans ((share a srcA b srcB (eqA.trans eqB.symm)).trans tagB))
  have leftUnique := assemble leftKey (fun g hg => (locals g hg).1.leftUnique) (by
    intro a ha b hb eq
    have same := row_key_inj ((row_label scope ha).1.symm.trans (eq.trans (row_label scope hb).1))
    exact congrArg (supportedOwner q) same)
  have rightUnique := assemble rightKey (fun g hg => (locals g hg).1.rightUnique) (by
    intro a ha b hb eq
    exact shares_same_owner scope ha hb eq)
  have available : total ⊆ q.2.2 := by
    intro j hj
    obtain ⟨g,hg,found⟩ := List.mem_flatMap.mp hj
    exact (read hg found).1
  have whole : Full (q.2.1.map rowKey) q.2.2 total := by
    refine ⟨available,leftUnique,rightUnique,exact_row_count (unique.map row_key_inj) leftUnique ?_⟩
    intro key
    constructor
    · rintro used
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      exact scope j (available hj)
    · rintro used
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      let g := supportedOwner q i
      have hg : g ∈ buckets := every_row_tagged hi
      have here : rowKey i ∈ keysIn q (supportedLabels q) g :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,List.contains_iff_mem.mpr (rows_in_iff.mpr ⟨hi,rfl⟩)⟩)
      obtain ⟨j,hj,key⟩ := full_uses_row (keys_nodup unique _ g) (jobs_in_scope scope _ g)
        (locals g hg).1 here
      exact List.mem_map.mpr ⟨j,List.mem_flatMap.mpr ⟨g,hg,hj⟩,key⟩
  refine ⟨whole,?_⟩
  intro a ha b hb apart
  obtain ⟨g,hg,aHere⟩ := List.mem_flatMap.mp ha
  obtain ⟨h,hh,bHere⟩ := List.mem_flatMap.mp hb
  by_cases eq : g = h
  · subst h
    exact (locals g hg).2 a aHere b bHere apart
  · apply Bool.eq_false_of_not_eq_true
    intro conflict
    obtain ⟨_,aTag⟩ := read hg aHere
    obtain ⟨_,bTag⟩ := read hh bHere
    exact eq (aTag.symm.trans
      ((selected_conflict_same_owner unique scope whole ha hb apart conflict).trans bTag))

theorem supported_factors_iff {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2) :
    (∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs) ↔
    ∀ g ∈ groups (supportedLabels q) q.2.1, ∃ xs, Full (keysIn q (supportedLabels q) g) (jobsIn q (supportedLabels q) g) xs ∧
      Safe q.1 xs := by
  constructor
  · rintro ⟨xs,full,safe⟩ g _
    exact ⟨localJobs (rowsIn (supportedLabels q) q.2.1 g) xs,local_full unique scope full,
      fun a ha b hb cross => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 cross⟩
  · intro found
    classical
    let picks (g : Nat) : List Job := if h : g ∈ groups (supportedLabels q) q.2.1 then Classical.choose (found g h) else []
    exact ⟨_,glue_supported unique scope (picks := picks) fun g hg => by
      simpa only [picks,dite_eq_left hg] using Classical.choose_spec (found g hg)⟩

#print axioms required_pair_same_owner
#print axioms selected_conflict_same_owner
#print axioms links_visible
#print axioms refines_visible
#print axioms glue_supported
#print axioms supported_factors_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported
