import ResidualBorrowedCoverExposureModesNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.IncidentEquality.Batch
  (lookup aliases)

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

abbrev JobVerdict := Option (Option (List Job))

def inverseJob (ls : Edges) (entries : List Indexed) (j : Job) : Option Indexed :=
  entries.findSome? fun item => if rename (lookup ls) item == j then some item else none

def inverseJobs (ls : Edges) (entries : List Indexed) (jobs : List Job) : List Indexed :=
  jobs.filterMap (inverseJob ls entries)

theorem inverse_job_sound {ls : Edges} {entries : List Indexed} {j : Job} {i : Indexed}
    (hit : inverseJob ls entries j = some i) : i ∈ entries ∧ rename (lookup ls) i = j := by
  obtain ⟨pref,item,tail,shape,found,_⟩ := List.findSome?_eq_some_iff.mp hit
  split at found
  next equal =>
    cases found
    exact ⟨by rw [shape]; simp,beq_iff_eq.mp equal⟩
  next => cases found

theorem inverse_job_total {ls : Edges} {entries : List Indexed} {j : Job}
    (seen : j ∈ entries.map (rename (lookup ls))) : (inverseJob ls entries j).isSome = true := by
  cases got : inverseJob ls entries j with
  | none =>
    obtain ⟨item,source,rfl⟩ := List.mem_map.mp seen
    have no := List.findSome?_eq_none_iff.mp got item source
    simp at no
  | some => rfl

theorem inverse_jobs_exact {ls : Edges} {entries : List Indexed} {jobs : List Job}
    (within : jobs ⊆ entries.map (rename (lookup ls))) :
    inverseJobs ls entries jobs ⊆ entries ∧
      (inverseJobs ls entries jobs).map (rename (lookup ls)) = jobs := by
  constructor
  · intro i hi
    obtain ⟨j,_,hit⟩ := List.mem_filterMap.mp hi
    exact (inverse_job_sound hit).1
  · induction jobs with
    | nil => rfl
    | cons j jobs ih =>
      have decodes := inverse_job_total (within (List.mem_cons_self ..))
      cases recovered : inverseJob ls entries j with
      | none => simp [recovered] at decodes
      | some i =>
        have image := (inverse_job_sound recovered).2
        simp only [inverseJobs,List.filterMap_cons,recovered,List.map_cons,image]
        exact congrArg (List.cons j) (ih (fun _ h => within (List.mem_cons_of_mem _ h)))

def decidePlaced (q : Request) (ds : List Detail) (ls : Edges) : JobVerdict :=
  if acceptsConditional q ls ds then
    let jobs := maximum (recolored ls q.2.zipIdx)
    if jobs.length == q.1.2 then some (some ((inverseJobs ls q.2.zipIdx jobs).map Prod.fst))
    else some none
  else none

def runPlaced (q : Request) : JobVerdict :=
  let ds := details q
  decidePlaced q ds (aliases (joined (ds.map Prod.fst)))

def namesVerdict (v : JobVerdict) : Verdict := v.map (Option.map (List.map Prod.fst))

theorem decide_placed_names (q : Request) (ds : List Detail) (ls : Edges) :
    namesVerdict (decidePlaced q ds ls) = decideConditional q ds ls := by
  unfold decidePlaced decideConditional
  split
  next gate =>
    dsimp only []
    split
    next count =>
      let jobs := maximum (recolored ls q.2.zipIdx)
      have exactNames := congrArg (List.map (fun j : Job => j.1)) (inverse_jobs_exact
        (ls := ls) (entries := q.2.zipIdx) (jobs := jobs) maximum_available).2
      simpa only [namesVerdict,Option.map_some,List.map_map,Function.comp_def,rename,rekey] using
        congrArg (fun values => some (some values)) exactNames
    next => rfl
  next => rfl

theorem placed_names (q : Request) : namesVerdict (runPlaced q) = runConditional q :=
  decide_placed_names _ _ _

theorem placed_sat {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runPlaced ((table,left.length),live) = some (some xs)) :
    Full left live xs ∧ Safe table xs := by
  let ds := details ((table,left.length),live)
  let ls := aliases (joined (ds.map Prod.fst))
  change decidePlaced ((table,left.length),live) ds ls = _ at hit
  unfold decidePlaced at hit
  split at hit
  next gate =>
    dsimp only [] at hit
    split at hit
    next count =>
      let jobs := maximum (recolored ls live.zipIdx)
      have full : Full left (recolored ls live.zipIdx) jobs :=
        ⟨maximum_available,maximum_left _,maximum_right _,beq_iff_eq.mp count⟩
      have ⟨subset,image⟩ := inverse_jobs_exact (ls := ls) full.available
      have original := backward_joint unique scope subset (image.symm ▸ full)
      exact (Option.some.inj (Option.some.inj hit)) ▸ original
    next => cases hit
  next => cases hit

theorem placed_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : runPlaced ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  apply conditional_unsat unique scope
  rw [← placed_names,hit]
  rfl

def finishPlaced (q : Request) : JobVerdict :=
  let table := strengthened q
  runPlaced ((table,q.1.2),close table q.1.2 q.2)

def learnedPlaced (q : Request) : JobVerdict :=
  match runPlaced q with
  | none => finishPlaced q
  | some result => some result

theorem learned_placed_names (q : Request) : namesVerdict (learnedPlaced q) = runLearned q := by
  unfold learnedPlaced runLearned
  rw [← placed_names q]
  cases result : runPlaced q with
  | none =>
    simpa only [namesVerdict,Option.map_none,finishPlaced,finish] using
      placed_names ((strengthened q,q.1.2),close (strengthened q) q.1.2 q.2)
  | some => rfl

theorem learned_placed_sat {left : List Clause'} {table : Rows} {live xs : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : learnedPlaced ((table,left.length),live) = some (some xs)) :
    Full left live xs ∧ Safe table xs := by
  unfold learnedPlaced at hit
  split at hit
  next =>
    let q : Request := ((table,left.length),live)
    let now := strengthened q
    let remaining := close now left.length live
    have sub : remaining ⊆ live := (iterate_cut_sublist now left.length live live.length).subset
    have narrowScope : InScope left remaining := fun j hj => scope j (sub hj)
    change runPlaced ((now,left.length),remaining) = some (some xs) at hit
    obtain ⟨full,safe⟩ := placed_sat unique narrowScope hit
    exact ⟨⟨fun _ h => sub (full.available h),full.leftUnique,full.rightUnique,full.count⟩,
      closure_implies_original safe⟩
  next found => exact placed_sat unique scope (found.trans hit)

theorem learned_placed_unsat {left : List Clause'} {table : Rows} {live : List Job}
    (unique : left.Nodup) (scope : InScope left live)
    (hit : learnedPlaced ((table,left.length),live) = some none) :
    ¬ ∃ xs, Full left live xs ∧ Safe table xs := by
  apply run_learned_unsat unique scope
  rw [← learned_placed_names,hit]
  rfl

#print axioms inverse_jobs_exact
#print axioms placed_names
#print axioms placed_sat
#print axioms learned_placed_names
#print axioms learned_placed_sat
#print axioms learned_placed_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
