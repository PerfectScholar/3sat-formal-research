import ResidualBorrowedCoverSupportedFactors

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1450000

abbrev Plan := Edges × List Nat

def choosePlan (q : Query) (plans : Plan × Plan) : Verdict :=
  if decide (plans.1.2.length < plans.2.2.length) then
    match solvePieces q plans.2.1 plans.2.2 with
    | none => dispatch q plans.1.1 plans.1.2
    | some r => some r
  else dispatch q plans.1.1 plans.1.2

def plan (q : Query) (ls : Edges) : Plan := (ls,groups ls q.2.1)

def runSupported (q : Query) : Verdict :=
  choosePlan q (plan q (labels q),plan q (supportedLabels q))

private theorem witnessed_exact {r : Verdict} : witnessed r = true ↔ ∃ values, r = some (some values) := by
  cases r with
  | none => simp [witnessed]
  | some o => cases o <;> simp [witnessed]

theorem supported_pieces_sat {q : Query} {values : List Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : solvePieces q (supportedLabels q) (groups (supportedLabels q) q.2.1) = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  classical
  let gs := groups (supportedLabels q) q.2.1
  let rs := gs.map (piece q (supportedLabels q))
  change combine rs = _ at hit
  unfold combine at hit
  split at hit
  next => cases hit
  next =>
    split at hit
    next success =>
      have called (g : Nat) (hg : g ∈ gs) :
          ∃ xs, Full (keysIn q (supportedLabels q) g) (jobsIn q (supportedLabels q) g) xs ∧
            Safe q.1 xs ∧ xs.map Prod.fst = namesOf (piece q (supportedLabels q) g) := by
        obtain ⟨vs,reported⟩ := witnessed_exact.mp
          (List.all_eq_true.mp success _ (List.mem_map_of_mem hg))
        obtain ⟨xs,full,safe,eq⟩ := piece_sat unique scope reported
        exact ⟨xs,full,safe,by rw [reported]; exact eq⟩
      let picks (g : Nat) : List Job := if h : g ∈ gs then Classical.choose (called g h) else []
      have evidence (g : Nat) (hg : g ∈ gs) :
          Full (keysIn q (supportedLabels q) g) (jobsIn q (supportedLabels q) g) (picks g) ∧
            Safe q.1 (picks g) ∧ (picks g).map Prod.fst = namesOf (piece q (supportedLabels q) g) := by
        simpa only [picks,dite_eq_left hg] using (Classical.choose_spec (called g hg))
      have fullSafe := glue_supported unique scope (picks := picks) fun g hg => ⟨(evidence g hg).1,(evidence g hg).2.1⟩
      have out := Option.some.inj (Option.some.inj hit)
      refine ⟨gs.flatMap picks,fullSafe.1,fullSafe.2,?_⟩
      rw [← out,List.map_flatMap]
      change gs.flatMap (fun g => (picks g).map Prod.fst) =
        (gs.map (piece q (supportedLabels q))).flatMap namesOf
      rw [List.flatMap_map]
      exact List.flatMap_congr (fun g hg => (evidence g hg).2.2)
    next => cases hit

theorem supported_pieces_unsat {q : Query}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : solvePieces q (supportedLabels q) (groups (supportedLabels q) q.2.1) = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  unfold solvePieces combine at hit
  split at hit
  next failed =>
    obtain ⟨r,hr,answer⟩ := List.any_eq_true.mp failed
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    intro global
    exact piece_unsat unique scope (beq_iff_eq.mp answer) ((supported_factors_iff unique scope).mp global g hg)
  next =>
    split at hit <;> cases hit

theorem retains_prior_results (q : Query) (old : (runFactored q).isSome = true) :
    (runSupported q).isSome = true := by
  unfold runSupported choosePlan
  split
  next =>
    split
    next => exact old
    next => rfl
  next => exact old

theorem support_sat {q : Query} {values : List Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runSupported q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  unfold runSupported choosePlan at hit
  split at hit
  next =>
    split at hit
    next => exact factored_sat unique scope hit
    next found => exact supported_pieces_sat unique scope (found.trans hit)
  next => exact factored_sat unique scope hit

theorem support_unsat {q : Query}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runSupported q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  unfold runSupported choosePlan at hit
  split at hit
  next =>
    split at hit
    next => exact factored_unsat unique scope hit
    next found => exact supported_pieces_unsat unique scope (found.trans hit)
  next => exact factored_unsat unique scope hit

theorem refined_refutation {q : Query} {g : Nat}
    (gain : (groups (labels q) q.2.1).length < (groups (supportedLabels q) q.2.1).length)
    (seen : g ∈ groups (supportedLabels q) q.2.1)
    (hit : piece q (supportedLabels q) g = some none) :
    runSupported q = some none := by
  have reported : (combine ((groups (supportedLabels q) q.2.1).map (piece q (supportedLabels q)))) =
      some none := by
    have any : ((groups (supportedLabels q) q.2.1).map (piece q (supportedLabels q))).any rejected =
        true := List.any_eq_true.mpr ⟨_,List.mem_map_of_mem seen,beq_iff_eq.mpr hit⟩
    simp only [combine,any,ite_true]
  unfold runSupported choosePlan plan
  simp only [decide_eq_true gain,ite_true,solvePieces,reported]

def solveSupportedFactors (f : Rows) : Verdict :=
  if f.all legalRow then
    runSupported (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_supported_sat {f : Rows} {values : List Nat} (hit : solveSupportedFactors f = some (some values)) :
    f.eval values.contains = true := by
  unfold solveSupportedFactors at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,rfl⟩ := support_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_supported_unsat {f : Rows} (hit : solveSupportedFactors f = some none) : ¬ f.Satisfiable := by
  unfold solveSupportedFactors at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact support_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms supported_pieces_sat
#print axioms supported_pieces_unsat
#print axioms retains_prior_results
#print axioms refined_refutation
#print axioms solve_supported_sat
#print axioms solve_supported_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported
