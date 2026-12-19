import ResidualAffineBoundarySyndromeGuardPathOneMiddleNative
import ResidualAffineBoundarySyndromeGuardPathBypassRegionsControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire)
open BypassRegions.Controls (guardedCrossing)

set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

theorem guarded_crossing_compiles_ternary :
    strip guardedCrossing = ([[(10,true),(11,true)],[(12,true),(13,true)],[(10,true),(14,true),(13,true)]],[]) := by
  decide +kernel

def twoMiddle : List Wire :=
  [(some (10,true),(0,2)),(some (11,true),(2,3)),(some (12,true),(3,4)),(some (13,true),(4,1))]

theorem chained_middles_stay : ports twoMiddle = [] := by
  decide +kernel

def raw : CNF Nat :=
  [[(10,true),(0,true)],[(11,true),(0,false)],[(12,true),(1,true)],[(13,true),(1,false)],
   [(14,true),(0,false),(1,true)]]

theorem raw_crossing_attempt : attempt 0 0 1 ([],raw) = some true := by
  decide +kernel

theorem raw_crossing_solves_before_fallback (fallback : Nat) :
    solveCNF 0 0 1 fallback raw = some true := by
  simp only [solveCNF,raw_crossing_attempt,Option.orElse_some]

end CanonicalResidual.PhaseJoin.GuardPathProjection.OneMiddle.Controls
