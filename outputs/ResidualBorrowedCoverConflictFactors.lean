import ResidualBorrowedCoverBranchClosureNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ChainMatching (clash)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (aliases lookup representative representative_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (Walk walk_eq)
open scoped List

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

abbrev Query := Rows × (List Nat × List Job)

def linksFrom (table : Rows) (jobs : List Job) (a : Job) : Edges :=
  (jobs.filter (blocked table a)).map fun b => (rowNo a,rowNo b)

def links (table : Rows) (jobs : List Job) : Edges :=
  jobs.flatMap (linksFrom table jobs)

def labels (q : Query) : Edges := aliases (links q.1 q.2.2)

def owner (q : Query) (row : Nat) : Nat := lookup (labels q) row

def groups (labels : Edges) (rows : List Nat) : List Nat :=
  (rows.map (lookup labels)).dedup

def rowsIn (labels : Edges) (rows : List Nat) (g : Nat) : List Nat :=
  rows.filter (fun r => lookup labels r == g)

def jobsIn (q : Query) (labels : Edges) (g : Nat) : List Job :=
  localJobs (rowsIn labels q.2.1 g) q.2.2

def keysIn (q : Query) (labels : Edges) (g : Nat) : List Clause' :=
  localLeft q.2.1 (rowsIn labels q.2.1 g)

theorem link_iff {table : Rows} {jobs : List Job} {r s : Nat} :
    (r,s) ∈ links table jobs ↔
      ∃ a ∈ jobs, ∃ b ∈ jobs, rowNo a = r ∧ rowNo b = s ∧ blocked table a b = true := by
  constructor
  · intro edge
    obtain ⟨a,ha,after⟩ := List.mem_flatMap.mp edge
    obtain ⟨b,hb,ends⟩ := List.mem_map.mp after
    exact ⟨a,ha,b,(List.mem_filter.mp hb).1,congrArg Prod.fst ends,congrArg Prod.snd ends,
      (List.mem_filter.mp hb).2⟩
  · rintro ⟨a,ha,b,hb,rfl,rfl,deny⟩
    exact List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨hb,deny⟩,rfl⟩⟩

theorem blocked_same_owner {q : Query} {a b : Job} (ha : a ∈ q.2.2) (hb : b ∈ q.2.2)
    (deny : blocked q.1 a b = true) : owner q (rowNo a) = owner q (rowNo b) := by
  change representative (links q.1 q.2.2) (rowNo a) = representative (links q.1 q.2.2) (rowNo b)
  exact (representative_exact ..).mpr (.single (.inl (link_iff.mpr ⟨a,ha,b,hb,rfl,rfl,deny⟩)))

theorem finest_separation {q : Query} {color : Nat → Nat}
    (respects : ∀ a ∈ q.2.2, ∀ b ∈ q.2.2, blocked q.1 a b = true → color (rowNo a) = color (rowNo b))
    {r s : Nat} (same : owner q r = owner q s) : color r = color s := by
  have onEdge {u v : Nat} (inGraph : (u,v) ∈ links q.1 q.2.2) : color u = color v := by
    obtain ⟨a,ha,b,hb,rfl,rfl,denied⟩ := link_iff.mp inGraph
    exact respects a ha b hb denied
  exact walk_eq color (fun _ _ e => e.elim onEdge (fun back => (onEdge back).symm))
    ((representative_exact (links q.1 q.2.2) r s).mp same)

theorem rows_in_iff {ls : Edges} {rows : List Nat} {g r : Nat} :
    r ∈ rowsIn ls rows g ↔ r ∈ rows ∧ lookup ls r = g := by
  simp [rowsIn]

theorem every_row_tagged {ls : Edges} {rows : List Nat} {r : Nat} (hr : r ∈ rows) :
    lookup ls r ∈ groups ls rows := List.mem_dedup.mpr (List.mem_map_of_mem hr)

theorem keys_count (q : Query) (ls : Edges) (g : Nat) :
    (keysIn q ls g).length = (rowsIn ls q.2.1 g).length := by
  have same : q.2.1.filter (rowsIn ls q.2.1 g).contains = rowsIn ls q.2.1 g := by
    unfold rowsIn
    apply List.filter_congr
    intro r hr
    apply Bool.eq_iff_iff.mpr
    exact List.contains_iff_mem.trans (by simp [hr])
  simp only [keysIn,localLeft,List.length_map,same]

theorem jobs_in_scope {q : Query} (scope : InScope (q.2.1.map rowKey) q.2.2) (ls : Edges) (g : Nat) :
    InScope (keysIn q ls g) (jobsIn q ls g) :=
  local_scope scope

theorem keys_nodup {q : Query} (unique : q.2.1.Nodup) (ls : Edges) (g : Nat) :
    (keysIn q ls g).Nodup := local_left_unique unique _

private theorem row_key_inj : Function.Injective rowKey := by
  intro a b eq
  simpa [rowKey] using eq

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

theorem glue {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {picks : Nat → List Job}
    (locals : ∀ g ∈ groups (labels q) q.2.1, Full (keysIn q (labels q) g) (jobsIn q (labels q) g) (picks g) ∧
      Safe q.1 (picks g)) :
    Full (q.2.1.map rowKey) q.2.2 ((groups (labels q) q.2.1).flatMap picks) ∧
      Safe q.1 ((groups (labels q) q.2.1).flatMap picks) := by
  let buckets := groups (labels q) q.2.1
  let total := buckets.flatMap picks
  have read {g} (hg : g ∈ buckets) {j} (hj : j ∈ picks g) : j ∈ q.2.2 ∧ owner q (rowNo j) = g := by
    have original := local_jobs_iff.mp ((locals g hg).1.available hj)
    exact ⟨original.1,(rows_in_iff.mp original.2).2⟩
  have assemble (field : Job → Clause')
      (uniqueField : ∀ g ∈ buckets, ((picks g).map field).Nodup)
      (share : ∀ a ∈ q.2.2, ∀ b ∈ q.2.2, field a = field b → owner q (rowNo a) = owner q (rowNo b)) :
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
    exact congrArg (owner q) same)
  have rightUnique := assemble rightKey (fun g hg => (locals g hg).1.rightUnique) (by
    intro a ha b hb eq
    by_cases same : leftKey a = leftKey b
    · have rowEq := row_key_inj ((row_label scope ha).1.symm.trans (same.trans (row_label scope hb).1))
      exact congrArg (owner q) rowEq
    · exact blocked_same_owner ha hb (blocked_iff.mpr ⟨same,Or.inl eq⟩))
  have available : total ⊆ q.2.2 := by
    intro j hj
    obtain ⟨g,hg,found⟩ := List.mem_flatMap.mp hj
    exact (read hg found).1
  refine ⟨⟨available,leftUnique,rightUnique,exact_row_count (unique.map row_key_inj) leftUnique ?_⟩,?_⟩
  · intro key
    constructor
    · rintro used
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp used
      exact scope j (available hj)
    · rintro used
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
      let g := owner q i
      have hg : g ∈ buckets := every_row_tagged hi
      have here : rowKey i ∈ keysIn q (labels q) g :=
        List.mem_map_of_mem (List.mem_filter.mpr ⟨hi,List.contains_iff_mem.mpr (rows_in_iff.mpr ⟨hi,rfl⟩)⟩)
      obtain ⟨j,hj,key⟩ := full_uses_row (keys_nodup unique _ g) (jobs_in_scope scope _ g)
        (locals g hg).1 here
      exact List.mem_map.mpr ⟨j,List.mem_flatMap.mpr ⟨g,hg,hj⟩,key⟩
  · intro a ha b hb apart
    obtain ⟨g,hg,aHere⟩ := List.mem_flatMap.mp ha
    obtain ⟨h,hh,bHere⟩ := List.mem_flatMap.mp hb
    by_cases eq : g = h
    · subst h
      exact (locals g hg).2 a aHere b bHere apart
    · apply Bool.eq_false_of_not_eq_true
      intro conflict
      obtain ⟨aSrc,aTag⟩ := read hg aHere
      obtain ⟨bSrc,bTag⟩ := read hh bHere
      exact eq (aTag.symm.trans
        ((blocked_same_owner aSrc bSrc (blocked_iff.mpr ⟨apart,Or.inr conflict⟩)).trans bTag))

theorem factors_iff {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2) :
    (∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs) ↔
    ∀ g ∈ groups (labels q) q.2.1, ∃ xs, Full (keysIn q (labels q) g) (jobsIn q (labels q) g) xs ∧
      Safe q.1 xs := by
  constructor
  · rintro ⟨xs,full,safe⟩ g _
    exact ⟨localJobs (rowsIn (labels q) q.2.1 g) xs,local_full unique scope full,
      fun a ha b hb cross => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 cross⟩
  · intro found
    classical
    let picks (g : Nat) : List Job := if h : g ∈ groups (labels q) q.2.1 then Classical.choose (found g h) else []
    exact ⟨_,glue unique scope (picks := picks) fun g hg => by
      simpa only [picks,dite_eq_left hg] using Classical.choose_spec (found g hg)⟩

#print axioms blocked_same_owner
#print axioms finest_separation
#print axioms keys_count
#print axioms glue
#print axioms factors_iff

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors
