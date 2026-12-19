import ResidualAffineBoundarySyndromeGuardPathBypassPairsNative
import ResidualAffineBoundarySyndromeGuardPathPropagationControls

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs.Controls

open Cslib.Logic.PL
open Cofactor (Assignment)
open AffineClauseLearning (pin)
open Propagation (Feasible enabled)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire Arc active active_mem)

set_option maxHeartbeats 1250000
set_option maxRecDepth 7500

def repeated : List Wire :=
  [(some (10,true),(0,2)),(some (11,true),(2,1)),
   (some (10,true),(0,3)),(some (11,true),(3,1))]

theorem repeated_share_one_clause : strip repeated = ([[(10,true),(11,true)]],[]) := by
  decide +kernel

theorem affine_pins_reject_pair : solveGraph 0 [pin (10,false),pin (11,false)] repeated = some false := by
  decide +kernel

def crossing : List Wire :=
  [(some (10,true),(0,2)),(some (11,true),(2,1)),
   (some (12,true),(0,3)),(some (13,true),(3,1)),(none,(2,3))]

def chosen : Assignment := fun i => i == 11 || i == 12

theorem crossing_naive_pairs_pass : (charges crossing [2,3]).eval chosen = true := by
  decide +kernel

theorem crossing_still_reaches : ¬ Feasible crossing chosen := by
  intro silent
  apply silent
  have first : Arc (active crossing (enabled chosen)) 0 2 :=
    active_mem.mpr ⟨(some (10,true),(0,2)),by decide,rfl,rfl⟩
  have middle : Arc (active crossing (enabled chosen)) 2 3 :=
    active_mem.mpr ⟨(none,(2,3)),by decide,rfl,rfl⟩
  have last : Arc (active crossing (enabled chosen)) 3 1 :=
    active_mem.mpr ⟨(some (13,true),(3,1)),by decide,rfl,rfl⟩
  exact ((Relation.ReflTransGen.single first).tail middle).tail last

theorem crossing_has_no_removable_pivot : pivots crossing = [] := by
  decide +kernel

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassPairs.Controls
