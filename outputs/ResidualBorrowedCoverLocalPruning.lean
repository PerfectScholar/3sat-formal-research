import ResidualBorrowedCoverSupportedFactorsNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch (lookup representative_exact)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.Merge (walk_eq)

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def resourceLabels (q : Query) : Edges := labels ([],q.2)

def refutedIn (q : Query) (ls : Edges) (g : Nat) : List Job :=
  let rows := rowsIn ls q.2.1 g
  let live := localJobs rows q.2.2
  live.filter fun a => refutes q.1 rows.length live a a

def refutedJobs (q : Query) : List Job :=
  let ls := resourceLabels q
  (groups ls q.2.1).flatMap (refutedIn q ls)

def removeJobs (q : Query) (removed : List Job) : Query :=
  (q.1,(q.2.1,q.2.2.filter fun a => !removed.contains a))

def pruned (q : Query) : Query := removeJobs q (refutedJobs q)

theorem refuted_jobs_excluded {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {xs : List Job}
    (full : Full (q.2.1.map rowKey) q.2.2 xs) (safe : Safe q.1 xs)
    {a : Job} (picked : a ∈ xs) : a ∉ refutedJobs q := by
  intro removed
  obtain ⟨g,_,inGroup⟩ := List.mem_flatMap.mp removed
  have hit := List.mem_filter.mp inGroup
  let rs := rowsIn (resourceLabels q) q.2.1 g
  have localFull : Full (keysIn q (resourceLabels q) g) (jobsIn q (resourceLabels q) g) (localJobs rs xs) :=
    local_full unique scope full
  have localSafe : Safe q.1 (localJobs rs xs) :=
    fun x hx y hy cross => safe x (local_jobs_iff.mp hx).1 y (local_jobs_iff.mp hy).1 cross
  have here : a ∈ localJobs rs xs :=
    local_jobs_iff.mpr ⟨picked,(local_jobs_iff.mp hit.1).2⟩
  have no := safe_pair_not_refuted (keys_nodup unique (resourceLabels q) g)
    (jobs_in_scope scope (resourceLabels q) g) localFull localSafe here here
  rw [keys_count q (resourceLabels q) g] at no
  exact Bool.false_ne_true (no.symm.trans hit.2)

theorem pruned_sub (q : Query) : (pruned q).2.2 ⊆ q.2.2 :=
  fun _ h => (List.mem_filter.mp h).1

theorem pruned_scope {q : Query} (scope : InScope (q.2.1.map rowKey) q.2.2) :
    InScope ((pruned q).2.1.map rowKey) (pruned q).2.2 :=
  fun j hj => scope j (pruned_sub q hj)

theorem pruned_full_iff {q : Query} {xs : List Job} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) (safe : Safe q.1 xs) :
    Full (q.2.1.map rowKey) q.2.2 xs ↔ Full ((pruned q).2.1.map rowKey) (pruned q).2.2 xs := by
  constructor
  · intro full
    refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
    intro a picked
    have absent := refuted_jobs_excluded unique scope full safe picked
    have flag : (refutedJobs q).contains a = false :=
      Bool.eq_false_of_not_eq_true fun yes => absent (List.contains_iff_mem.mp yes)
    refine List.mem_filter.mpr ⟨full.available picked,?_⟩
    rw [flag]
    rfl
  · intro full
    exact ⟨fun _ h => pruned_sub q (full.available h),full.leftUnique,full.rightUnique,full.count⟩

private theorem active_before_prune {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {a b : Job}
    (ha : a ∈ (pruned q).2.2) (hb : b ∈ (pruned q).2.2)
    (active : kind q.1 q.2.1.length (pruned q).2.2 a b = some true) :
    kind q.1 q.2.1.length q.2.2 a b = some true := by
  by_cases sameL : leftKey a = leftKey b
  · simp [kind,sameL] at active
  by_cases sameR : rightKey a = rightKey b
  · simp [kind,sameL,sameR]
  have flags : coSupports q.2.1.length (pruned q).2.2 (a.2,b.2) = true ∧
      blocked q.1 a b = true := by
    simp only [kind,beq_iff_eq,sameL,sameR,ite_false] at active
    split at active
    next yes => exact ⟨yes,Option.some.inj active⟩
    next => cases active
  have inj : Function.Injective rowKey := by
    intro x y eq
    simpa [rowKey] using eq
  have rowsUnique := unique.map inj
  have supported := (co_supports_exact rowsUnique (pruned_scope scope) ha hb sameL).mp
    (by simpa only [List.length_map] using flags.1)
  obtain ⟨xs,full,inA,inB⟩ := supported
  have oldFull : Full (q.2.1.map rowKey) q.2.2 xs :=
    ⟨fun _ h => pruned_sub q (full.available h),full.leftUnique,full.rightUnique,full.count⟩
  have old := (co_supports_exact rowsUnique scope (pruned_sub q ha) (pruned_sub q hb) sameL).mpr
    ⟨xs,oldFull,inA,inB⟩
  have bit : coSupports q.2.1.length q.2.2 (a.2,b.2) = true := by
    simpa only [List.length_map] using old
  simp [kind,sameL,sameR,bit,flags.2]

theorem pruned_refines_supported {q : Query} (unique : q.2.1.Nodup)
    (scope : InScope (q.2.1.map rowKey) q.2.2) {r s : Nat}
    (same : supportedOwner (pruned q) r = supportedOwner (pruned q) s) :
    supportedOwner q r = supportedOwner q s := by
  have preserve {i j : Nat} (edge : (i,j) ∈ supportedLinks (pruned q)) :
      supportedOwner q i = supportedOwner q j := by
    obtain ⟨d,hd,ends⟩ := List.mem_map.mp edge
    obtain ⟨report,flag⟩ := List.mem_filter.mp hd
    obtain ⟨⟨a,b⟩,pair,described⟩ := List.mem_filterMap.mp report
    obtain ⟨rec,classified,rfl⟩ := Option.map_eq_some_iff.mp described
    obtain ⟨v,hr,rfl⟩ := Option.map_eq_some_iff.mp classified
    have ⟨ha,hb,_⟩ := pairs_exact.mp pair
    have src {p : Indexed} (h : p ∈ (pruned q).2.2.zipIdx) : p.1 ∈ (pruned q).2.2 := by
      rw [← List.zipIdx_map_fst 0 (pruned q).2.2]
      exact List.mem_map_of_mem h
    have linked := active_before_prune unique scope (src ha) (src hb) (hr.trans (congrArg some flag))
    have sameOwner := required_pair_same_owner (pruned_sub q (src ha)) (pruned_sub q (src hb)) linked
    exact (congrArg (supportedOwner q ∘ Prod.fst) ends).symm.trans
      (sameOwner.trans (congrArg (supportedOwner q ∘ Prod.snd) ends))
  exact walk_eq (supportedOwner q) (fun _ _ e => e.elim preserve (fun rev => (preserve rev).symm))
    ((representative_exact (supportedLinks (pruned q)) r s).mp same)

def tryPruned (q : Query) (gone : List Job) : Verdict :=
  if gone.isEmpty then runSupported q
  else match runSupported (removeJobs q gone) with
    | none => runSupported q
    | some v => some v

def runPruned (q : Query) : Verdict := tryPruned q (refutedJobs q)

private theorem answer_origin {q : Query} {a : Option (List Nat)} (hit : runPruned q = some a) :
    runSupported q = some a ∨ runSupported (pruned q) = some a := by
  unfold runPruned tryPruned at hit
  split at hit
  · exact Or.inl hit
  · split at hit
    next => exact Or.inl hit
    next v eq => exact Or.inr (eq.trans hit)

theorem pruned_sat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    {values : List Nat} (hit : runPruned q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  rcases answer_origin hit with old | new
  · exact support_sat unique scope old
  · obtain ⟨xs,full,safe,names⟩ := support_sat (q := pruned q) unique (pruned_scope scope) new
    exact ⟨xs,(pruned_full_iff unique scope safe).mpr full,safe,names⟩

theorem pruned_unsat {q : Query} (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runPruned q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  rcases answer_origin hit with old | new
  · exact support_unsat unique scope old
  · rintro ⟨xs,full,safe⟩
    exact support_unsat (q := pruned q) unique (pruned_scope scope) new
      ⟨xs,(pruned_full_iff unique scope safe).mp full,safe⟩

theorem retains_supported_results (q : Query) (prior : (runSupported q).isSome = true) :
    (runPruned q).isSome = true := by
  unfold runPruned tryPruned
  split
  · exact prior
  · split
    · exact prior
    · rfl

def solveLocalPruning (f : Rows) : Verdict :=
  if f.all legalRow then
    runPruned (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_local_pruning_sat {f : Rows} {values : List Nat}
    (hit : solveLocalPruning f = some (some values)) : f.eval values.contains = true := by
  unfold solveLocalPruning at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,rfl⟩ := pruned_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_local_pruning_unsat {f : Rows}
    (hit : solveLocalPruning f = some none) : ¬ f.Satisfiable := by
  unfold solveLocalPruning at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact pruned_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms refuted_jobs_excluded
#print axioms pruned_full_iff
#print axioms pruned_refines_supported
#print axioms pruned_sat
#print axioms pruned_unsat
#print axioms retains_supported_results
#print axioms solve_local_pruning_sat
#print axioms solve_local_pruning_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning
