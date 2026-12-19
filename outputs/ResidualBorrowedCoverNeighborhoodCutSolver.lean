import ResidualBorrowedCoverNeighborhoodCut

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1100000

def normalized (f : Rows) : List Job :=
  close (collisions f) (domains f).length (catalogue f)

def solveCut (f : Rows) : Verdict :=
  if f.all legalRow then fromSettled (collisions f) (domains f).length (normalized f) else none

private theorem normalized_sub (f : Rows) : normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

theorem solve_cut_sat {f : Rows} {vs : List Nat} (hit : solveCut f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveCut at hit
  split at hit
  next legal =>
    simp only [fromSettled] at hit
    split at hit
    next count =>
      have same := Option.some.inj (Option.some.inj hit)
      subst vs
      let core := quiet (collisions f) (normalized f)
      have full : Full (leftRows f) core (maximum core) := ⟨maximum_available,
        maximum_left _, maximum_right _, (beq_iff_eq.mp count).trans (left_count f).symm⟩
      have source : Full (leftRows f) (catalogue f) (maximum core) := by
        refine ⟨?_, full.leftUnique, full.rightUnique, full.count⟩
        intro j hj
        exact normalized_sub f (List.mem_filter.mp (full.available hj)).1
      exact (output_model_iff legal source).mpr (quiet_match_is_safe full)
    next => split at hit <;> simp at hit
  next => simp at hit

theorem solve_cut_unsat {f : Rows} (hit : solveCut f = some none) : ¬ f.Satisfiable := by
  intro sat
  obtain ⟨ps, full, safe⟩ := source_sat_has_safe_match sat
  have core : Full (leftRows f) (normalized f) ps := by
    simpa only [left_count, normalized] using (close_preserves (catalogue_scope f) full safe)
  have scope : InScope (leftRows f) (normalized f) :=
    fun j hj => catalogue_scope f j (normalized_sub f hj)
  have live := (reaches_exact scope).mpr ⟨ps, core⟩
  rw [left_count] at live
  unfold solveCut at hit
  split at hit
  next =>
    simp only [fromSettled] at hit
    split at hit
    next => simp at hit
    next => cases hit
  next => simp at hit

#print axioms solve_cut_sat
#print axioms solve_cut_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut
