import ResidualAffineCoverGuardScopePairSharedBarrier
import ResidualAffineCoverGuardScopePairControls

namespace CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Equations)
open PairEraseSemantic (emptyCube liveCube)
open CanonicalResidual.SameScopeTrim.BinaryClosure.PairBoundary.AffineProjection.Family (shift)

set_option maxRecDepth 15000
set_option maxHeartbeats 8500000

theorem both_orders_give_the_correct_cube_answers :
    run emptyCube = some false ∧ run emptyCube.reverse = some false ∧
      run liveCube = some true ∧ run liveCube.reverse = some true := by
  have emptyYes := keeps_greedy_decision ScopePair.Controls.same_order_completes_opposite_cubes.1
  have liveYes := keeps_greedy_decision ScopePair.Controls.same_order_completes_opposite_cubes.2
  have emptyOrder : run emptyCube = run emptyCube.reverse :=
    run_same_clause_membership (fun c => by simp only [List.mem_reverse])
  have liveOrder : run liveCube = run liveCube.reverse :=
    run_same_clause_membership (fun c => by simp only [List.mem_reverse])
  exact ⟨emptyOrder.trans emptyYes,emptyYes,liveOrder.trans liveYes,liveYes⟩

theorem cube_replay_repairs_greedy_order_choice :
    ScopePair.run liveCube = none ∧ run liveCube = some true := by
  exact ⟨ScopePair.Controls.fusion_order_changes_coverage.1,both_orders_give_the_correct_cube_answers.2.2.1⟩

theorem dedup_keeps_all_cube_lines :
    (compile (shift emptyCube)).2.length = 28 ∧ (compile (shift liveCube)).2.length = 21 := by
  decide +kernel

private abbrev sharedFano := (compile (shift NAE.fano)).2
private abbrev greedyFano := (ScopePair.compile (ScopePair.close (shift NAE.fano))).2

theorem shared_fano_has_same_denials :
    ∀ d : Equations,d ∈ sharedFano ↔ d ∈ greedyFano := by
  have forward : sharedFano.all greedyFano.contains = true := by decide +kernel
  have backward : greedyFano.all sharedFano.contains = true := by decide +kernel
  exact fun d => ⟨fun h => List.contains_iff_mem.mp (List.all_eq_true.mp forward d h),
    fun h => List.contains_iff_mem.mp (List.all_eq_true.mp backward d h)⟩

theorem shared_fano_still_stalls : run NAE.fano = none ∧ ¬ NAE.fano.Satisfiable := by
  have previous := ScopePair.Controls.fano_rank_two_still_stalls
  have well : EUThreeSAT.syntaxCheck NAE.fano = true := by decide +kernel
  have same := AffineCoverPairClosure.run_same_membership [] shared_fano_has_same_denials
  rw [run,ite_eq_left well]
  rw [ScopePair.run,ite_eq_left well] at previous
  exact ⟨same.trans previous.1,previous.2⟩

end CanonicalResidual.PhaseJoin.AffineCoverGuard.Restriction.ScopePair.Shared.Controls

