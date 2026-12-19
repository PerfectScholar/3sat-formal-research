import ResidualAffineBoundarySyndromeGuardPathPropagationNative

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Controls

open Cslib.Logic.PL
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire clash bySet)

set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def cascade : List Wire :=
  [(some (0,true),(0,1)),(some (0,false),(0,2)),(some (1,true),(2,1))]

theorem cascade_one_round : step cascade [] = [(0,true)] := by
  decide +kernel

theorem cascade_reaches_second_guard : saturate cascade = [(0,true),(1,true)] := by
  decide +kernel

def bothSigns : List Wire := [(some (0,true),(0,1)),(some (0,false),(0,1))]

theorem opposite_pins_reject : solveGraph 0 [] bothSigns = some false := by
  decide +kernel

def paired : List Wire := [(some (0,true),(0,2)),(some (1,true),(2,1))]

theorem pair_has_no_unary_deduction : saturate paired = [] := by
  decide +kernel

theorem pair_is_conflicting_when_both_open : clash (bySet paired [(0,true),(1,true)]) = true := by
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.Propagation.Controls
