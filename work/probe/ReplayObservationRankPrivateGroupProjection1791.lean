import ResidualAffineObservationRankPrivateGroupProjectionNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Replay

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open AffineRows (Equations)
open AffineClauseVolume (Query Satisfiable)
open AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open PrivateGroupMass (directions bill)

set_option maxHeartbeats 7000000
set_option maxRecDepth 24000

private def base : Equations := [⟨[1,2,3],false⟩]
private def alternating : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(2,true)],[(0,false),(1,true)],[(0,false),(2,false)]]
private def frame : CNF Nat := [[(3,true),(4,true)],[(3,false),(4,false)]]
private def anchored : Query := (base,alternating ++ frame)
private def bare : Query := (base,alternating)

theorem varying_pair_cover :
    bill 3 (directions base [3,4]) alternating = 8 ∧
    PrivateGroupOverlap.test 3 base [3,4] alternating = false ∧
    decideBlock (obstruction base [3,4] alternating) = some false ∧
    eligible 3 anchored alternating = true := by
  decide +kernel

theorem observation_rank_drops :
    rank anchored.1 anchored.2.distinctVars = 4 ∧
    rank (obstruction base [3,4] alternating).1 [3,4] = 2 := by
  decide +kernel

theorem actual_deletion_order :
    step 3 4 anchored = bare ∧ (step 3 4 bare).2 = [] := by
  have eq : (step 3 4 anchored == bare) = true := by decide +kernel
  have gone : ((step 3 4 bare).2 == []) = true := by decide +kernel
  exact ⟨beq_iff_eq.mp eq,beq_iff_eq.mp gone⟩

private theorem older_steps_fixed :
    RankOneClosure.step anchored = anchored ∧
    PrivateDirection.step anchored = anchored ∧
    PrivateGroupMass.step 3 4 anchored = anchored ∧
    PrivateGroupOverlap.step 3 4 anchored = anchored := by
  have checks :
      (RankOneClosure.step anchored == anchored) = true ∧
      (PrivateDirection.step anchored == anchored) = true ∧
      (PrivateGroupMass.step 3 4 anchored == anchored) = true ∧
      (PrivateGroupOverlap.step 3 4 anchored == anchored) = true := by
    decide +kernel
  exact ⟨beq_iff_eq.mp checks.1,beq_iff_eq.mp checks.2.1,
    beq_iff_eq.mp checks.2.2.1,beq_iff_eq.mp checks.2.2.2⟩

private theorem old_affine_fixed : RankOneClosure.close anchored = anchored := by
  exact Function.iterate_fixed older_steps_fixed.1 anchored.2.length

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
  exact Function.iterate_fixed older_steps_fixed.2.2.2 anchored.2.length

private theorem anchored_sat : Satisfiable anchored := by
  let a : Assignment := fun v => v == 1 || v == 2 || v == 4
  have rows : AffineRows.test anchored.1 a = true := by decide +kernel
  have ordinary : anchored.2.eval a = true := by decide +kernel
  exact ⟨a,(AffineRows.test_exact ..).mp rows,ordinary⟩

attribute [local irreducible] Absorbed.finish PrivateDirection.solve PrivateGroupMass.solve PrivateGroupOverlap.solve in
private theorem old_reports_none : PrivateGroupOverlap.solve 4 0 0 anchored = none := by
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
  simp [PrivateGroupOverlap.solve,old_overlap_fixed,finish,budget]

private theorem newly_cleared : (prepare 4 anchored).2 = [] := by
  unfold prepare close
  rw [old_overlap_fixed]
  change ((step 3 4)^[6] anchored).2 = []
  rw [Function.iterate_succ_apply,actual_deletion_order.1,Function.iterate_succ_apply]
  exact List.eq_nil_iff_forall_not_mem.mpr fun c seen =>
    List.not_mem_nil (actual_deletion_order.2 ▸ (iterate_shape 3 4 (step 3 4 bare) 4).2.subset seen)

theorem anchored_recovers :
    PrivateGroupOverlap.solve 4 0 0 anchored = none ∧ solve 4 0 0 anchored = some true :=
  ⟨old_reports_none,solve_of_cleared newly_cleared anchored_sat⟩

private def tiling : CNF Nat :=
  [[(0,true),(1,true)],[(0,true),(1,false)],[(0,false),(1,true)],[(0,false),(1,false)]]

theorem exact_cover_has_block :
    bill 3 (directions [] []) tiling = 8 ∧
    decideBlock (obstruction [] [] tiling) = some true := by
  decide +kernel

private def codimensionTwo : Problem := ([],[[⟨[0],false⟩,⟨[1],false⟩]])

theorem codimension_two_declined :
    decideBlock codimensionTwo = none ∧ HasBlock codimensionTwo := by
  refine ⟨by decide +kernel,?_⟩
  refine ⟨fun _ => true,?_,?_⟩
  · simp [codimensionTwo,AffineSystem.Holds]
  · intro O used
    obtain rfl := List.mem_singleton.mp used
    intro both
    have bad := both (⟨[0],false⟩ : AffineRows.Eqn) List.mem_cons_self
    rw [AffineEquation.Holds] at bad
    exact Bool.noConfusion (show true = false from bad)

end CanonicalResidual.PhaseJoin.AffineObservationRank.Conditioned.Shared.Absorbed.PrivateGroupProjection.Replay

