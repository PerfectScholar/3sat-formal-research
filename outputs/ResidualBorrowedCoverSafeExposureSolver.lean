import ResidualBorrowedCoverSafeExposure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1650000

def chosenModes (p : Profile) : Option Modes :=
  match safeProfileModes p with
  | some m => some m
  | none => certifiedModes p

def keptOptions (p : Profile) : List Job :=
  match chosenModes p with
  | none => p.1.2.2
  | some m => m.1.getD [] ++ m.2.getD []

def compressCertified (q : Query) : Query :=
  compressWith q fun g => keptOptions (blockProfile q (resourceLabels q) g)

theorem certified_sublist (q : Query) : (compressCertified q).2.2.Sublist q.2.2 := List.filter_sublist

private theorem chosen_origin {p : Profile} {m : Modes} (hit : chosenModes p = some m) :
    safeProfileModes p = some m ∨ certifiedModes p = some m := by
  unfold chosenModes at hit
  split at hit
  next prior => exact Or.inl (prior.trans hit)
  next => exact Or.inr hit

theorem chosen_modes_sound {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {m : Modes} (hit : chosenModes p = some m) {b : Bool} {ys : List Job} (picked : useMode m b = some ys) :
    Full left p.1.2.2 ys ∧ Safe p.1.1 ys := by
  rcases chosen_origin hit with old | refined
  · exact safe_modes_sound fit old picked
  · have evidence := certified_modes_sound fit u refined picked
    exact ⟨evidence.1,evidence.2.1⟩

theorem chosen_modes_cover {p : Profile} {left : List Clause'} (fit : Fits p left) (u : left.Nodup)
    {m : Modes} (hit : chosenModes p = some m) {xs : List Job}
    (full : Full left p.1.2.2 xs) (safe : Safe p.1.1 xs) :
    ∃ b ys, useMode m b = some ys ∧ exposure p ys ⊆ exposure p xs := by
  rcases chosen_origin hit with old | refined
  · exact safe_modes_cover fit old full
  · exact certified_modes_cover fit u refined full safe

theorem certify_compress_exact {q : Query} (valid : Valid q) :
    Feasible q ↔ Feasible (compressCertified q) := by
  refine compress_with_exact valid (fun g => keptOptions (blockProfile q (resourceLabels q) g)) ?_
  intro xs full safe g
  dsimp only []
  let ls := resourceLabels q
  let p := blockProfile q ls g
  let old := localJobs (rowsIn ls q.2.1 g) xs
  have oldFull : Full (keysIn q ls g) (jobsIn q ls g) old := local_full valid.1 valid.2 full
  have oldSafe : Safe q.1 old :=
    fun a ha b hb apart => safe a (local_jobs_iff.mp ha).1 b (local_jobs_iff.mp hb).1 apart
  have fit : Fits p (keysIn q ls g) := ⟨(keys_count q ls g).symm,jobs_in_scope valid.2 ls g⟩
  have unique := keys_nodup valid.1 ls g
  cases seen : chosenModes p with
  | none =>
    refine ⟨old,oldFull,oldSafe,?_,fun _ h => h⟩
    change old ⊆ keptOptions p
    unfold keptOptions
    rw [seen]
    exact oldFull.available
  | some m =>
    obtain ⟨b,ys,chosen,dominates⟩ := chosen_modes_cover fit unique seen oldFull oldSafe
    have ⟨complete,safe⟩ := chosen_modes_sound fit unique seen chosen
    refine ⟨ys,complete,safe,?_,dominates⟩
    intro j hj
    change j ∈ keptOptions p
    unfold keptOptions
    rw [seen]
    cases b with
    | false =>
      change m.1 = some ys at chosen
      exact List.mem_append_left _ (by simpa only [chosen,Option.getD_some] using hj)
    | true =>
      change m.2 = some ys at chosen
      exact List.mem_append_right _ (by simpa only [chosen,Option.getD_some] using hj)

def dispatchCertified (q r : Query) : Verdict :=
  if decide (r.2.2.length < q.2.2.length) then
    match runClosed r with
    | none => runExposure q
    | some v => some v
  else runExposure q

def runCertifiedExposure (q : Query) : Verdict := dispatchCertified q (compressCertified q)

private theorem verdict_from {q : Query} {v : Option (List Nat)}
    (hit : runCertifiedExposure q = some v) :
    runExposure q = some v ∨ runClosed (compressCertified q) = some v := by
  unfold runCertifiedExposure dispatchCertified at hit
  split at hit
  · split at hit
    next => exact Or.inl hit
    next r used => exact Or.inr (used.trans hit)
  · exact Or.inl hit

private theorem compressed_valid {q : Query} (valid : Valid q) : Valid (compressCertified q) :=
  ⟨valid.1,fun j hj => valid.2 j ((certified_sublist q).subset hj)⟩

theorem certified_exposure_sat {q : Query} (valid : Valid q) {vs : List Nat}
    (hit : runCertifiedExposure q = some (some vs)) : Answer q vs := by
  rcases verdict_from hit with old | selected
  · exact exposure_sat valid old
  · obtain ⟨xs,full,safe,same⟩ := closed_sat (compressed_valid valid) selected
    exact ⟨xs,⟨fun _ h => (certified_sublist q).subset (full.available h),
      full.leftUnique,full.rightUnique,full.count⟩,safe,same⟩

theorem certified_exposure_unsat {q : Query} (valid : Valid q) (hit : runCertifiedExposure q = some none) :
    ¬ Feasible q := by
  rcases verdict_from hit with old | selected
  · exact exposure_unsat valid old
  · exact fun m => closed_unsat (compressed_valid valid) selected ((certify_compress_exact valid).mp m)

theorem retains_exposure_decisions (q : Query) (prior : (runExposure q).isSome = true) :
    (runCertifiedExposure q).isSome = true := by
  unfold runCertifiedExposure dispatchCertified
  split
  · split
    · exact prior
    · rfl
  · exact prior

def solveCertifiedExposure (f : Rows) : Verdict :=
  if f.all legalRow then
    runCertifiedExposure (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_certified_exposure_sat {f : Rows} {vs : List Nat} (hit : solveCertifiedExposure f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveCertifiedExposure at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,exactNames⟩  := certified_exposure_sat ⟨List.nodup_range,source_scope f⟩ hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    have eval := (output_model_iff legal original).mpr safe
    have eq : vs.contains = (xs.map Prod.fst).contains := by
      funext n
      apply Bool.eq_iff_iff.mpr
      simpa only [List.contains_iff_mem] using (exactNames n).symm
    rwa [eq]
  next => cases hit

theorem solve_certified_exposure_unsat {f : Rows} (hit : solveCertifiedExposure f = some none) : ¬ f.Satisfiable := by
  unfold solveCertifiedExposure at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact certified_exposure_unsat ⟨List.nodup_range,source_scope f⟩ hit ⟨xs,reduced,safe⟩
  next => cases hit


#print axioms compress_with_exact
#print axioms chosen_modes_sound
#print axioms chosen_modes_cover
#print axioms certify_compress_exact
#print axioms certified_exposure_sat
#print axioms certified_exposure_unsat
#print axioms retains_exposure_decisions
#print axioms solve_certified_exposure_sat
#print axioms solve_certified_exposure_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure.Exposure.Safe
