import ResidualBorrowedCoverLocalPruningNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open scoped List
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup)

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

abbrev FilteredBoard := Nat × List Job
abbrev Target := Nat × FilteredBoard
abbrev BoundaryRecord := Job × List FilteredBoard

instance : DecidableEq FilteredBoard := fun a b =>
  decidable_of_iff (a == b) beq_iff_eq

def keptAgainst (table : Rows) (a : Job) (live : List Job) : List Job :=
  live.filter fun b => !disagrees table a b

def targetAt (q : Query) (ls : Edges) (g : Nat) : Target :=
  let rows := rowsIn ls q.2.1 g
  (g,(rows.length,localJobs rows q.2.2))

def cutTargets (q : Query) (ls : Edges) : List Target :=
  (groups ls q.2.1).map (targetAt q ls)

def targetRequests (table : Rows) (ls : Edges) (targets : List Target) (a : Job) : List FilteredBoard :=
  let other := targets.filter fun t => t.1 != lookup ls (rowNo a)
  other.map fun t => (t.2.1,keptAgainst table a t.2.2)

def boundaryRecords (q : Query) : List BoundaryRecord :=
  let ls := resourceLabels q
  let targets := cutTargets q ls
  q.2.2.map fun a => (a,targetRequests q.1 ls targets a)

def distinctRequests (records : List BoundaryRecord) : List FilteredBoard :=
  (records.flatMap Prod.snd).dedup

def rejectedRequests (table : Rows) (records : List BoundaryRecord) : List FilteredBoard :=
  (distinctRequests records).filter fun b => rejected (runLearned ((table,b.1),b.2))

theorem cached_rejection_iff {table : Rows} {records : List BoundaryRecord} {req : FilteredBoard} :
    req ∈ rejectedRequests table records ↔
    (∃ r ∈ records, req ∈ r.2) ∧ runLearned ((table,req.1),req.2) = some none := by
  simp only [rejectedRequests,distinctRequests,List.mem_filter,List.mem_dedup,List.mem_flatMap,
    rejected,beq_iff_eq]

def rejectedPlacements (q : Query) : List Job :=
  let records := boundaryRecords q
  let failed := rejectedRequests q.1 records
  (records.filter fun r => r.2.any failed.contains).map Prod.fst

def screened (q : Query) : Query := removeJobs q (rejectedPlacements q)

theorem compatible_local_full {q : Query} {ls : Edges} {g : Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {xs : List Job} (full : Full (q.2.1.map rowKey) q.2.2 xs)
    (safe : Safe q.1 xs) {a : Job} (ha : a ∈ xs) :
    Full (keysIn q ls g) (keptAgainst q.1 a (jobsIn q ls g))
      (localJobs (rowsIn ls q.2.1 g) xs) := by
  have localFull : Full (keysIn q ls g) (jobsIn q ls g) (localJobs (rowsIn ls q.2.1 g) xs) :=
    local_full unique scope full
  refine ⟨?_,localFull.leftUnique,localFull.rightUnique,localFull.count⟩
  intro b hb
  have stays : disagrees q.1 a b = false := by
    apply Bool.eq_false_of_not_eq_true
    intro bad
    have gates := Bool.and_eq_true_iff.mp bad
    have cross := bne_iff_ne.mp (Bool.and_eq_true_iff.mp gates.1).1
    have no := safe a ha b (local_jobs_iff.mp hb).1 cross
    exact Bool.false_ne_true (no.symm.trans gates.2)
  exact List.mem_filter.mpr ⟨localFull.available hb,by rw [stays]; rfl⟩

theorem placement_survives_foreign_tests {q : Query}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {xs : List Job} (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs)
    {a : Job} (ha : a ∈ xs) : a ∉ rejectedPlacements q := by
  intro excluded
  obtain ⟨r,filtered,eq⟩ := List.mem_map.mp excluded
  have chosen := List.mem_filter.mp filtered
  obtain ⟨pivot,_,rfl⟩ := List.mem_map.mp chosen.1
  change pivot = a at eq
  subst pivot
  obtain ⟨req,inRecord,failed⟩ := List.any_eq_true.mp chosen.2
  have failedCall := (cached_rejection_iff.mp (List.contains_iff_mem.mp failed)).2
  obtain ⟨t,foreign,rfl⟩ := List.mem_map.mp inRecord
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp foreign).1
  let ls := resourceLabels q
  let inside := localJobs (rowsIn ls q.2.1 g) xs
  have book : InScope (keysIn q ls g) (keptAgainst q.1 a (jobsIn q ls g)) :=
    fun j hj => jobs_in_scope scope ls g j (List.mem_filter.mp hj).1
  have localSafe : Safe q.1 inside :=
    fun x hx y hy cross => safe x (local_jobs_iff.mp hx).1 y (local_jobs_iff.mp hy).1 cross
  have reported : runLearned ((q.1,(rowsIn ls q.2.1 g).length),
      keptAgainst q.1 a (jobsIn q ls g)) = some none :=
    failedCall
  rw [← keys_count q ls g] at reported
  exact run_learned_unsat (keys_nodup unique ls g) book reported
    ⟨inside,compatible_local_full unique scope full safe ha,localSafe⟩

theorem screened_scope {q : Query} (scope : InScope (q.2.1.map rowKey) q.2.2) :
    InScope ((screened q).2.1.map rowKey) (screened q).2.2 :=
  fun j hj => scope j (List.mem_filter.mp hj).1

theorem screening_exact {q : Query} {xs : List Job} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) (safe : Safe q.1 xs) :
    Full (q.2.1.map rowKey) q.2.2 xs ↔ Full ((screened q).2.1.map rowKey) (screened q).2.2 xs := by
  constructor
  · intro full
    refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
    intro a ha
    have survives := placement_survives_foreign_tests unique scope full safe ha
    have absent : (rejectedPlacements q).contains a = false :=
      Bool.eq_false_of_not_eq_true fun yes => survives (List.contains_iff_mem.mp yes)
    refine List.mem_filter.mpr ⟨full.available ha,?_⟩
    rw [absent]
    rfl
  · intro full
    exact ⟨fun _ h => (List.mem_filter.mp (full.available h)).1,full.leftUnique,full.rightUnique,full.count⟩

def tryScreened (q : Query) (gone : List Job) : Verdict :=
  if gone.isEmpty then runPruned q
  else match runPruned (removeJobs q gone) with
    | none => runPruned q
    | some v => some v

def runScreened (q : Query) : Verdict := tryScreened q (rejectedPlacements q)

private theorem reported_by {q : Query} {a : Option (List Nat)} (hit : runScreened q = some a) :
    runPruned q = some a ∨ runPruned (screened q) = some a := by
  unfold runScreened tryScreened at hit
  split at hit
  · exact Or.inl hit
  · split at hit
    next => exact Or.inl hit
    next v eq => exact Or.inr (eq.trans hit)

theorem screened_sat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {values : List Nat} (hit : runScreened q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  rcases reported_by hit with old | new
  · exact pruned_sat unique scope old
  · obtain ⟨xs,full,safe,names⟩ := pruned_sat (q := screened q) unique (screened_scope scope) new
    exact ⟨xs,(screening_exact unique scope safe).mpr full,safe,names⟩

theorem screened_unsat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runScreened q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  rcases reported_by hit with old | new
  · exact pruned_unsat unique scope old
  · rintro ⟨xs,full,safe⟩
    exact pruned_unsat (q := screened q) unique (screened_scope scope) new
      ⟨xs,(screening_exact unique scope safe).mp full,safe⟩

theorem keeps_pruned_decisions (q : Query) (prior : (runPruned q).isSome = true) :
    (runScreened q).isSome = true := by
  unfold runScreened tryScreened
  split
  · exact prior
  · split
    · exact prior
    · rfl

def solveInterfaceScreened (f : Rows) : Verdict :=
  if f.all legalRow then
    runScreened (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_interface_sat {f : Rows} {values : List Nat}
    (hit : solveInterfaceScreened f = some (some values)) : f.eval values.contains = true := by
  unfold solveInterfaceScreened at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,rfl⟩ := screened_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_interface_unsat {f : Rows}
    (hit : solveInterfaceScreened f = some none) : ¬ f.Satisfiable := by
  unfold solveInterfaceScreened at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact screened_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms cached_rejection_iff
#print axioms compatible_local_full
#print axioms placement_survives_foreign_tests
#print axioms screening_exact
#print axioms screened_sat
#print axioms screened_unsat
#print axioms keeps_pruned_decisions
#print axioms solve_interface_sat
#print axioms solve_interface_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface
