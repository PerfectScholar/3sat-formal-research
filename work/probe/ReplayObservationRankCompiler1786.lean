import ResidualAffineObservationRankSharedZeroTerminal
import ResidualAffineObservationRankSharedModelBridge

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.ModelCoverage.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin
open AffineObservationRank.Conditioned.Shared
open CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack (query solve)

set_option maxHeartbeats 13500000
set_option maxRecDepth 26000

private def unit : CNF Nat := [[(0,true)]]

theorem unit_positive : unit ∈ ThreeSAT := by
  refine ⟨?_,⟨fun _ => true,rfl⟩⟩
  intro r hr
  obtain rfl := List.mem_singleton.mp hr
  decide +kernel

private def countermodel (v : Nat) : Bool :=
  ([2,5,8,10,11,14,20,26,28,29,32,38,47,56,59,61,62,65,71,74,76,77,80,86,92,94,95,98,104] : List Nat).contains v

theorem unit_affine_countermodel :
    AffineRows.test (query unit).1 countermodel = true ∧ (query unit).2.eval countermodel = false := by
  decide +kernel

theorem raw_unit_terminal :
    choose 0 (query unit) = none ∧
    AffineObservationRank.Conditioned.solve 0 0 (query unit) = none ∧
    AffineObservationRank.Conditioned.Shared.solve 0 0 (query unit) = none := by
  apply zero_caps_terminal ((query_exact unit).mpr unit_positive) _ unit_affine_countermodel.2
  exact (AffineRows.test_exact ..).mp unit_affine_countermodel.1

theorem raw_unit_stalls : solve 0 0 unit = none := by
  unfold solve
  rw [AffineObservationRank.Conditioned.Shared.Stack.execute_eq]
  exact raw_unit_terminal.2.2

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.SharedStack.ModelCoverage.Replay