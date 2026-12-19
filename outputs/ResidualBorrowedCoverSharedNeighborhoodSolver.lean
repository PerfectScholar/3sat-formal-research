import ResidualBorrowedCoverSharedNeighborhood

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1200000

def normalized (f : Rows) : List Job :=
  settle (collisions f) (domains f).length (catalogue f)

def fromSettled (table : Rows) (count : Nat) (live : List Job) : Verdict :=
  let picked := maximum (quiet table live)
  if picked.length == count then some (some (picked.map Prod.fst))
  else if reaches count live then none else some none

def solveShared (f : Rows) : Verdict :=
  if f.all legalRow then fromSettled (collisions f) (domains f).length (normalized f) else none

private theorem normalized_sub (f : Rows) : normalized f ⊆ catalogue f :=
  (iterate_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

theorem normalized_scope (f : Rows) : InScope (leftRows f) (normalized f) :=
  fun j hj => catalogue_scope f j (normalized_sub f hj)

theorem normalized_fixed (f : Rows) : push (collisions f) (leftRows f).length (normalized f) = normalized f := by
  rw [left_count]
  exact settle_fixed ..

theorem solve_shared_sat {f : Rows} {vs : List Nat} (hit : solveShared f = some (some vs)) :
    f.eval vs.contains = true := by
  unfold solveShared at hit
  split at hit
  next legal =>
    simp only [fromSettled] at hit
    split at hit
    next count =>
      have same := Option.some.inj (Option.some.inj hit)
      subst vs
      let core := quiet (collisions f) (normalized f)
      have full : Full (leftRows f) core (maximum core) := ⟨maximum_available,
        maximum_left _,maximum_right _,(beq_iff_eq.mp count).trans (left_count f).symm⟩
      have source : Full (leftRows f) (catalogue f) (maximum core) := by
        refine ⟨?_,full.leftUnique,full.rightUnique,full.count⟩
        intro j hj
        exact normalized_sub f (List.mem_filter.mp (full.available hj)).1
      exact (output_model_iff legal source).mpr (quiet_match_is_safe full)
    next =>
      split at hit <;> simp at hit
  next => simp at hit

theorem solve_shared_unsat {f : Rows} (hit : solveShared f = some none) : ¬ f.Satisfiable := by
  intro sat
  obtain ⟨ps,full,safe⟩ := source_sat_has_safe_match sat
  have core : Full (leftRows f) (normalized f) ps := by
    simpa only [left_count,normalized] using (settle_preserves (catalogue_scope f) full safe)
  have live := (reaches_exact (normalized_scope f)).mpr ⟨ps,core⟩
  rw [left_count] at live
  unfold solveShared at hit
  split at hit
  next =>
    simp only [fromSettled] at hit
    split at hit
    next => simp at hit
    next => cases hit
  next => simp at hit

theorem solve_shared_iff_least {f : Rows} (legal : f.all legalRow = true) :
    ((solveShared f).getD none).isSome = true ↔
      HasLeast (leftRows f) (collisions f) (normalized f) := by
  rw [← certified_least_iff (normalized_scope f) (normalized_fixed f),left_count]
  let b := reaches (domains f).length (quiet (collisions f) (normalized f))
  change ((solveShared f).getD none).isSome = true ↔ b = true
  have splitAt (hb : b = true) : ((maximum (quiet (collisions f) (normalized f))).length ==
      (domains f).length) = true := hb
  by_cases ok : b = true
  · simp [solveShared,legal,fromSettled,splitAt ok,ok]
  · have fail : ¬ ((maximum (quiet (collisions f) (normalized f))).length == (domains f).length) = true := ok
    cases alive : reaches (domains f).length (normalized f) <;> simp [solveShared,legal,fromSettled,fail,alive,ok]

#print axioms solve_shared_sat
#print axioms solve_shared_unsat
#print axioms solve_shared_iff_least

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood
