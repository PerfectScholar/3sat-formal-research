import ResidualBorrowedCoverBranchClosure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1300000

def finish (q : Request) : Verdict :=
  let table := strengthened q
  runConditional ((table,q.1.2),close table q.1.2 q.2)

def runLearned (q : Request) : Verdict :=
  match runConditional q with
  | none => finish q
  | some result => some result

private theorem close_subset {table : Rows} {count : Nat} {live : List Job} :
    close table count live ⊆ live :=
  (iterate_cut_sublist table count live live.length).subset

theorem finish_sat {left : List Clause'} {table : Rows} {live : List Job} {values : List Nat}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : finish ((table,left.length),live) = some (some values)) :
    ∃ xs, Full left live xs ∧ Safe table xs ∧ xs.map Prod.fst = values := by
  let newTable := strengthened ((table,left.length),live)
  let remaining := close newTable left.length live
  have contain : remaining ⊆ live := close_subset
  have scope' : InScope left remaining := fun j hj => scope j (contain hj)
  change runConditional ((newTable,left.length),remaining) = _ at hit
  obtain ⟨xs,full,safe,output⟩ := conditional_sat unique scope' hit
  exact ⟨xs,⟨fun _ h => contain (full.available h),full.leftUnique,full.rightUnique,full.count⟩,
    closure_implies_original safe,output⟩

theorem finish_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : finish ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  let newTable := strengthened ((table,left.length),live)
  let remaining := close newTable left.length live
  have contain : remaining ⊆ live := close_subset
  have scope' : InScope left remaining := fun j hj => scope j (contain hj)
  change runConditional ((newTable,left.length),remaining) = _ at hit
  rintro ⟨xs,full,safe⟩
  have kept : Safe newTable xs := closure_preserves unique scope full safe
  exact conditional_unsat unique scope' hit ⟨xs,close_preserves scope full kept,kept⟩

theorem run_learned_sat {left : List Clause'} {table : Rows} {live : List Job} {values : List Nat}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runLearned ((table,left.length),live) = some (some values)) :
    ∃ xs, Full left live xs ∧ Safe table xs ∧ xs.map Prod.fst = values := by
  unfold runLearned at hit
  split at hit
  next => exact finish_sat unique scope hit
  next recorded =>
    exact conditional_sat unique scope (recorded.trans hit)

theorem run_learned_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runLearned ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  unfold runLearned at hit
  split at hit
  next => exact finish_unsat unique scope hit
  next recorded =>
    exact conditional_unsat unique scope (recorded.trans hit)

theorem runs_keep_decisions (q : Request) (yes : (runConditional q).isSome = true) :
    runLearned q = runConditional q := by
  unfold runLearned
  cases hit : runConditional q with
  | none => simp [hit] at yes
  | some r => rfl

def solveLearned (f : Rows) : Verdict :=
  if f.all legalRow then runLearned ((collisions f,(domains f).length),NeighborhoodCut.normalized f)
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) : InScope (leftRows f) (NeighborhoodCut.normalized f) :=
  fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_learned_sat {f : Rows} {values : List Nat} (hit : solveLearned f = some (some values)) :
    f.eval values.contains = true := by
  unfold solveLearned at hit
  split at hit
  next legal =>
    rw [← left_count] at hit
    obtain ⟨xs,full,safe,rfl⟩ := run_learned_sat (left_rows_unique f) (source_scope f) hit
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_learned_unsat {f : Rows} (hit : solveLearned f = some none) : ¬ f.Satisfiable := by
  unfold solveLearned at hit
  split at hit
  next =>
    rw [← left_count] at hit
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    exact run_learned_unsat (left_rows_unique f) (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms finish_sat
#print axioms finish_unsat
#print axioms runs_keep_decisions
#print axioms solve_learned_sat
#print axioms solve_learned_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs
