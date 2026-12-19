import ResidualAffineObservationRankPrivateGroupReadingsNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open PrivateGroupProjection (Problem obstruction HasBlock)
open PrivateGroupMass (directions bill)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

set_option maxHeartbeats 12500000
set_option maxRecDepth 26000

private def base : Equations := [⟨[0,2,4],false⟩,⟨[1,3,5],false⟩]
private def interior : CNF Nat :=
  [[(0,true),(1,true)],[(4,true),(5,true)],[(4,false),(5,true)],[(0,true),(1,false)]]
private def frame : CNF Nat := [[(2,true),(3,true)],[(2,false),(3,false)]]
private def anchored : Query := (base,interior ++ frame)
private def remnant : Query := (base,frame)
private def problem : Problem := obstruction base [2,3] interior
private def codimensionTwo : Problem := ([],[[⟨[0],false⟩,⟨[1],false⟩]])

theorem rank_two_positive_verdict :
    PrivateGroupProjection.decideBlock codimensionTwo = none ∧
    decideBlock 0 0 0 codimensionTwo = some true := by
  decide +kernel

theorem projected_points_recover :
    bill 3 (directions base [2,3]) interior = 8 ∧
    PrivateGroupProjection.decideBlock problem = none ∧
    AffineClauseVolume.solve (compile problem) = some false ∧
    eligible 3 4 0 0 anchored interior = true := by
  decide +kernel

theorem shared_reading_counts :
    (reduced problem).length = 4 ∧
    ((reduced problem).map List.length).sum = 8 ∧
    (bank (reduced problem)).length = 2 ∧
    observationRank (compile problem) = 2 ∧
    observationRank anchored = 4 := by
  decide +kernel

theorem actual_deletion_order :
    step 4 0 0 anchored = remnant ∧ step 4 0 0 remnant = remnant := by
  have checks :
      (step 4 0 0 anchored == remnant) = true ∧
      (step 4 0 0 remnant == remnant) = true := by
    decide +kernel
  exact ⟨beq_iff_eq.mp checks.1,beq_iff_eq.mp checks.2⟩

private theorem older_steps_fixed :
    RankOneClosure.step anchored = anchored ∧
    PrivateDirection.step anchored = anchored ∧
    PrivateGroupMass.step 3 4 anchored = anchored ∧
    PrivateGroupOverlap.step 3 4 anchored = anchored ∧
    PrivateGroupProjection.step 3 4 anchored = anchored := by
  have checks :
      (RankOneClosure.step anchored == anchored) = true ∧
      (PrivateDirection.step anchored == anchored) = true ∧
      (PrivateGroupMass.step 3 4 anchored == anchored) = true ∧
      (PrivateGroupOverlap.step 3 4 anchored == anchored) = true ∧
      (PrivateGroupProjection.step 3 4 anchored == anchored) = true := by
    decide +kernel
  exact ⟨beq_iff_eq.mp checks.1,beq_iff_eq.mp checks.2.1,
    beq_iff_eq.mp checks.2.2.1,beq_iff_eq.mp checks.2.2.2.1,beq_iff_eq.mp checks.2.2.2.2⟩

private theorem old_affine_fixed : RankOneClosure.close anchored = anchored :=
  Function.iterate_fixed older_steps_fixed.1 anchored.2.length

private theorem old_private_fixed : PrivateDirection.prepare anchored = anchored := by
  unfold PrivateDirection.prepare PrivateDirection.close
  rw [old_affine_fixed]
  exact Function.iterate_fixed older_steps_fixed.2.1 anchored.2.length

private theorem old_mass_fixed : PrivateGroupMass.prepare 4 anchored = anchored := by
  unfold PrivateGroupMass.prepare PrivateGroupMass.close
  rw [old_private_fixed]
  exact Function.iterate_fixed older_steps_fixed.2.2.1 anchored.2.length

private theorem old_overlap_fixed : PrivateGroupOverlap.prepare 4 anchored = anchored := by
  unfold PrivateGroupOverlap.prepare PrivateGroupOverlap.close
  rw [old_mass_fixed]
  exact Function.iterate_fixed older_steps_fixed.2.2.2.1 anchored.2.length

private theorem old_projection_fixed : PrivateGroupProjection.prepare 4 anchored = anchored := by
  unfold PrivateGroupProjection.prepare PrivateGroupProjection.close
  rw [old_overlap_fixed]
  exact Function.iterate_fixed older_steps_fixed.2.2.2.2 anchored.2.length

private theorem anchored_sat : Satisfiable anchored := by
  let a : Assignment := fun v => ([0,3,4,5] : List Nat).contains v
  have rows : AffineRows.test anchored.1 a = true := by decide +kernel
  have ordinary : anchored.2.eval a = true := by decide +kernel
  exact ⟨a,(AffineRows.test_exact ..).mp rows,ordinary⟩

attribute [local irreducible] Absorbed.finish PrivateDirection.solve PrivateGroupMass.solve
  PrivateGroupOverlap.solve PrivateGroupProjection.solve in
private theorem old_reports_none : PrivateGroupProjection.solve 4 0 0 anchored = none := by
  have witness : AffineRows.test anchored.1 (fun _ => false) = true ∧
      anchored.2.eval (fun _ => false) = false := by decide +kernel
  have stack : Stack.execute 0 0 anchored = none := by
    rw [Stack.execute_eq]
    exact (zero_caps_terminal anchored_sat ((AffineRows.test_exact ..).mp witness.1) witness.2).2.2
  have finish : Absorbed.finish 0 0 anchored = none := by
    have body : anchored.2.isEmpty = false := rfl
    simp [Absorbed.finish,body,stack]
  have earlier : PrivateDirection.solve 0 0 anchored = none := by
    cases h : PrivateDirection.solve 0 0 anchored with
    | none => rfl
    | some b =>
      have yes := (PrivateDirection.solve_exact h).mpr anchored_sat
      subst b
      have empty := (PrivateDirection.zero_caps_iff_cleared anchored_sat).mp h
      rw [old_private_fixed] at empty
      have nonempty : anchored.2 ≠ [] := by decide +kernel
      exact (nonempty empty).elim
  have budget : PrivateGroupMass.solve 4 0 0 anchored = none := by
    simp [PrivateGroupMass.solve,old_mass_fixed,finish,earlier]
  have overlap : PrivateGroupOverlap.solve 4 0 0 anchored = none := by
    simp [PrivateGroupOverlap.solve,old_overlap_fixed,finish,budget]
  simp [PrivateGroupProjection.solve,old_projection_fixed,finish,overlap]

private theorem preparation_reduces : prepare 4 0 0 anchored = remnant := by
  unfold prepare close
  rw [old_projection_fixed]
  change (step 4 0 0)^[6] anchored = remnant
  rw [Function.iterate_succ_apply,actual_deletion_order.1]
  exact Function.iterate_fixed actual_deletion_order.2 5

attribute [local irreducible] AffineClauseVolume.solve PrivateGroupProjection.solve in
theorem anchored_recovers :
    PrivateGroupProjection.solve 4 0 0 anchored = none ∧ solve 4 0 0 anchored = some true := by
  refine ⟨old_reports_none,?_⟩
  have exit : AffineClauseVolume.solve remnant = some true := by decide +kernel
  simp [solve,preparation_reduces,onSignals,exit]

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Readings.Replay

