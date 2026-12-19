import ResidualBorrowedCoverMixedClosure

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1400000

def finishClosed (s : ClosureState) : Verdict :=
  if s.1 then some none
  else match runWithModes s.2.1 with
    | none => none
    | some none => some none
    | some (some vs) => some (some (s.2.2.foldl replay vs))

def runClosed (q : Query) : Verdict :=
  match finishClosed (closed q) with
  | none => runMixed q
  | some v => some v

theorem closed_no_two_mode_blocks {q : Query} (live : (closed q).1 = false) :
    (admitted (closed q).2.1).isEmpty = true := by
  apply Bool.eq_true_of_not_eq_false
  intro has
  have fixed := closure_fixed q
  unfold tick at fixed
  simp only [live,Bool.false_eq_true,ite_false] at fixed
  rw [has] at fixed
  simp only [Bool.false_eq_true,ite_false] at fixed
  split at fixed
  next =>
    have mismatch : true = false := (congrArg Prod.fst fixed).trans live
    cases mismatch
  next =>
    have stays : (advanceBoard (closed q).2.1).2.1.length = (closed q).2.1.2.1.length :=
      congrArg (fun s : ClosureState => s.2.1.2.1.length) fixed
    exact (Nat.ne_of_lt (admitted_removes_row has)) stays

theorem closed_sat {q : Query} (valid : Valid q) {vs : List Nat} (hit : runClosed q = some (some vs)) :
    Answer q vs := by
  unfold runClosed at hit
  split at hit
  next => exact mixed_sat valid.1 valid.2 hit
  next v attempt =>
    have got := attempt.trans hit
    unfold finishClosed at got
    split at got
    next => cases got
    next live =>
      have now := Bool.eq_false_of_not_eq_true live
      have trace : Trace q (closed q).2.1 (closed q).2.2 := by
        rcases trace_closed valid with good | bad
        · exact good.2
        · exact (Bool.false_ne_true (now.symm.trans bad.1)).elim
      split at got
      next => cases got
      next => cases got
      next values leaf =>
        obtain ⟨xs,whole,safe,rfl⟩ := with_modes_sat trace.valid.1 trace.valid.2 leaf
        have restored := trace.reconstruct (vs := xs.map Prod.fst) ⟨xs,whole,safe,fun _ => Iff.rfl⟩
        exact (Option.some.inj (Option.some.inj got)) ▸ restored

theorem closed_unsat {q : Query} (valid : Valid q) (hit : runClosed q = some none) :
    ¬ Feasible q := by
  unfold runClosed at hit
  split at hit
  next => exact mixed_unsat valid.1 valid.2 hit
  next v attempt =>
    have got := attempt.trans hit
    rcases trace_closed valid with ⟨live,trace⟩ | ⟨_,dead⟩
    · unfold finishClosed at got
      simp only [live,Bool.false_eq_true,ite_false] at got
      split at got
      next => cases got
      next leaf => exact fun existsModel =>
        with_modes_unsat trace.valid.1 trace.valid.2 leaf (trace.equiv.mp existsModel)
      next => cases got
    · exact dead

theorem keeps_mixed_decisions (q : Query) (prior : (runMixed q).isSome = true) :
    (runClosed q).isSome = true := by
  unfold runClosed
  split
  · exact prior
  · rfl

def solveMixedClosure (f : Rows) : Verdict :=
  if f.all legalRow then
    runClosed (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_closure_sat {f : Rows} {vs : List Nat} (hit : solveMixedClosure f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveMixedClosure at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,exactNames⟩ := closed_sat ⟨List.nodup_range,source_scope f⟩ hit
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

theorem solve_closure_unsat {f : Rows} (hit : solveMixedClosure f = some none) : ¬ f.Satisfiable := by
  unfold solveMixedClosure at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact closed_unsat ⟨List.nodup_range,source_scope f⟩ hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms closed_no_two_mode_blocks
#print axioms closed_sat
#print axioms closed_unsat
#print axioms keeps_mixed_decisions
#print axioms solve_closure_sat
#print axioms solve_closure_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors.Supported.LocalPruning.Interface.TwoModes.Mixed.Closure
