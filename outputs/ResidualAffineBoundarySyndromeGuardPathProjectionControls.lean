import ResidualAffineBoundarySyndromeGuardPathProjectionNative
import ResidualAffineBoundarySyndromeGuardReachControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Controls

open Cslib.Logic.PL Cslib.Complexity
open AffineClauseLearning (pin)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach.Controls (branches)

set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

theorem common_guards_one_row : project 2 [0,1,2] (branches 1) = some [[(0,true),(1,true)]] := by
  decide +kernel

theorem distinct_guards_one_row_declines : project 1 [0,1,2] (branches 2) = none := by
  decide +kernel

theorem distinct_guards_two_rows :
    project 2 [0,1,2] (branches 2) = some [[(0,true),(1,true)],[(0,true),(2,true)]] := by
  decide +kernel

theorem distinct_guards_respect_affine_pins :
    solveAt 2 ([pin (0,false),pin (1,false)],branches 2) [2] = some false := by
  decide +kernel

theorem distinct_guards_solve_before_fallback (fallback : Nat) :
    solveCNF 3 2 fallback (branches 2) = some true := by
  have present : [0,1,2] ⊆ (branches 2).distinctVars := by decide +kernel
  have got : project 2 (visible [] [0,1,2]) (branches 2) =
      some [[(0,true),(1,true)],[(0,true),(2,true)]] := distinct_guards_two_rows
  have recognized := attempt_discovers (q := ([],branches 2)) (width := 3) (by decide) present got
  cases h : attempt 3 2 ([],branches 2) with
  | none => simp [h] at recognized
  | some b =>
    have sat : AffineClauseVolume.Satisfiable ([],branches 2) := by
      refine ⟨fun _ => true,by simp [AffineSystem.Holds],?_⟩
      decide +kernel
    have yes := (attempt_exact h).mpr sat
    simp only [solveCNF,h,Option.orElse_some,yes]

end CanonicalResidual.PhaseJoin.GuardPathProjection.Controls
