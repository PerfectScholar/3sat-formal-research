import ResidualBorrowedCoverConflictFactors

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors

open Cslib.Logic.PL Cslib.Logic.PL.CSP Cslib.Complexity
open CanonicalResidual.OrientedLinkBatch

set_option maxRecDepth 19500
set_option maxHeartbeats 1350000

def rejected (r : Verdict) : Bool := r == some none

def witnessed (r : Verdict) : Bool := (r.getD none).isSome

def namesOf (r : Verdict) : List Nat := (r.getD none).getD []

def combine (rs : List Verdict) : Verdict :=
  if rs.any rejected then some none
  else if rs.all witnessed then some (some (rs.flatMap namesOf))
  else none

def piece (q : Query) (ls : Edges) (g : Nat) : Verdict :=
  runLearned ((q.1,(rowsIn ls q.2.1 g).length),jobsIn q ls g)

def solvePieces (q : Query) (ls : Edges) (gs : List Nat) : Verdict :=
  combine (gs.map (piece q ls))

def whole (q : Query) : Verdict := runLearned ((q.1,q.2.1.length),q.2.2)

def dispatch (q : Query) (ls : Edges) (gs : List Nat) : Verdict :=
  if decide (1 < gs.length) then
    match solvePieces q ls gs with
    | none => whole q
    | some r => some r
  else whole q

def runFactored (q : Query) : Verdict :=
  let ls := labels q
  dispatch q ls (groups ls q.2.1)

private theorem witnessed_exact {r : Verdict} : witnessed r = true ↔ ∃ values, r = some (some values) := by
  cases r with
  | none => simp [witnessed]
  | some o => cases o <;> simp [witnessed]

theorem piece_sat {q : Query} {ls : Edges} {g : Nat} {values : List Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : piece q ls g = some (some values)) :
    ∃ xs, Full (keysIn q ls g) (jobsIn q ls g) xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  unfold piece at hit
  rw [← keys_count q ls g] at hit
  exact run_learned_sat (keys_nodup unique ls g) (jobs_in_scope scope ls g) hit

theorem pieces_sat {q : Query} {values : List Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : solvePieces q (labels q) (groups (labels q) q.2.1) = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  classical
  let gs := groups (labels q) q.2.1
  let rs := gs.map (piece q (labels q))
  change combine rs = _ at hit
  unfold combine at hit
  split at hit
  next => cases hit
  next =>
    split at hit
    next success =>
      have called (g : Nat) (hg : g ∈ gs) :
          ∃ xs, Full (keysIn q (labels q) g) (jobsIn q (labels q) g) xs ∧
            Safe q.1 xs ∧ xs.map Prod.fst = namesOf (piece q (labels q) g) := by
        obtain ⟨vs,reported⟩ := witnessed_exact.mp
          (List.all_eq_true.mp success _ (List.mem_map_of_mem hg))
        obtain ⟨xs,full,safe,eq⟩ := piece_sat unique scope reported
        exact ⟨xs,full,safe,by rw [reported]; exact eq⟩
      let picks (g : Nat) : List Job := if h : g ∈ gs then Classical.choose (called g h) else []
      have evidence (g : Nat) (hg : g ∈ gs) :
          Full (keysIn q (labels q) g) (jobsIn q (labels q) g) (picks g) ∧
            Safe q.1 (picks g) ∧ (picks g).map Prod.fst = namesOf (piece q (labels q) g) := by
        simpa only [picks,dite_eq_left hg] using (Classical.choose_spec (called g hg))
      have fullSafe := glue unique scope (picks := picks) fun g hg => ⟨(evidence g hg).1,(evidence g hg).2.1⟩
      have out := Option.some.inj (Option.some.inj hit)
      refine ⟨gs.flatMap picks,fullSafe.1,fullSafe.2,?_⟩
      rw [← out,List.map_flatMap]
      change gs.flatMap (fun g => (picks g).map Prod.fst) =
        (gs.map (piece q (labels q))).flatMap namesOf
      rw [List.flatMap_map]
      exact List.flatMap_congr (fun g hg => (evidence g hg).2.2)
    next => cases hit

theorem piece_unsat {q : Query} {ls : Edges} {g : Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : piece q ls g = some none) :
    ¬ ∃ xs, Full (keysIn q ls g) (jobsIn q ls g) xs ∧ Safe q.1 xs := by
  unfold piece at hit
  rw [← keys_count q ls g] at hit
  exact run_learned_unsat (keys_nodup unique ls g) (jobs_in_scope scope ls g) hit

theorem pieces_unsat {q : Query}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : solvePieces q (labels q) (groups (labels q) q.2.1) = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  unfold solvePieces combine at hit
  split at hit
  next failed =>
    obtain ⟨r,hr,answer⟩ := List.any_eq_true.mp failed
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hr
    intro global
    exact piece_unsat unique scope (beq_iff_eq.mp answer) ((factors_iff unique scope).mp global g hg)
  next =>
    split at hit <;> cases hit

theorem factored_sat {q : Query} {values : List Nat}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runFactored q = some (some values)) :
    ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs ∧ xs.map Prod.fst = values := by
  have global (yes : whole q = some (some values)) :=
    run_learned_sat (left := q.2.1.map rowKey) (unique.map (by
      intro a b eq; simpa [rowKey] using eq)) scope (by simpa [whole] using yes)
  unfold runFactored dispatch at hit
  dsimp only [] at hit
  split at hit
  next =>
    split at hit
    next => exact global hit
    next found => exact pieces_sat unique scope (found.trans hit)
  next => exact global hit

theorem factored_unsat {q : Query}
    (unique : q.2.1.Nodup) (scope : InScope (q.2.1.map rowKey) q.2.2)
    (hit : runFactored q = some none) :
    ¬ ∃ xs, Full (q.2.1.map rowKey) q.2.2 xs ∧ Safe q.1 xs := by
  have global (yes : whole q = some none) :=
    run_learned_unsat (left := q.2.1.map rowKey) (unique.map (by
      intro a b eq; simpa [rowKey] using eq)) scope (by simpa [whole] using yes)
  unfold runFactored dispatch at hit
  dsimp only [] at hit
  split at hit
  next =>
    split at hit
    next => exact global hit
    next found => exact pieces_unsat unique scope (found.trans hit)
  next => exact global hit

def solveFactored (f : Rows) : Verdict :=
  if f.all legalRow then
    runFactored (collisions f,(List.range (domains f).length,NeighborhoodCut.normalized f))
  else none

private theorem source_sub (f : Rows) : NeighborhoodCut.normalized f ⊆ catalogue f :=
  (iterate_cut_sublist (collisions f) (domains f).length (catalogue f) (catalogue f).length).subset

private theorem source_scope (f : Rows) :
    InScope ((List.range (domains f).length).map rowKey) (NeighborhoodCut.normalized f) := by
  rw [source_left_rows]
  exact fun j hj => catalogue_scope f j (source_sub f hj)

theorem solve_factored_sat {f : Rows} {values : List Nat} (hit : solveFactored f = some (some values)) :
    f.eval values.contains = true := by
  unfold solveFactored at hit
  split at hit
  next legal =>
    obtain ⟨xs,full,safe,rfl⟩ := factored_sat List.nodup_range (source_scope f) hit
    rw [source_left_rows] at full
    have original : Full (leftRows f) (catalogue f) xs :=
      ⟨fun _ h => source_sub f (full.available h),full.leftUnique,full.rightUnique,full.count⟩
    exact (output_model_iff legal original).mpr safe
  next => cases hit

theorem solve_factored_unsat {f : Rows} (hit : solveFactored f = some none) : ¬ f.Satisfiable := by
  unfold solveFactored at hit
  split at hit
  next =>
    intro sat
    obtain ⟨xs,full,safe⟩ := source_sat_has_safe_match sat
    have reduced : Full (leftRows f) (NeighborhoodCut.normalized f) xs := by
      simpa only [NeighborhoodCut.normalized,left_count] using close_preserves (catalogue_scope f) full safe
    rw [← source_left_rows] at reduced
    exact factored_unsat List.nodup_range (source_scope f) hit ⟨xs,reduced,safe⟩
  next => cases hit

#print axioms pieces_sat
#print axioms pieces_unsat
#print axioms factored_sat
#print axioms factored_unsat
#print axioms solve_factored_sat
#print axioms solve_factored_unsat

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.Rekey.PairSupport.JointSupport.Conditional.LearnedPairs.Factors
