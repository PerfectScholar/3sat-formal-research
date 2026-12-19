import ResidualAffineBoundarySyndromeGuardPathBypassRegionsNative
import ResidualAffineBoundarySyndromeGuardPathBypassPairsControls
import BinaryCoreBarrier

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions.Controls

open Cslib.Logic.PL
open BoundaryStates (MajorityClosed majority)
open Cofactor (Assignment)
open GuardedCoreProjection (Projects)
open BypassPairs.Controls (crossing chosen)
open Propagation (Feasible enabled)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.GuardReach (Wire active clash clash_exact)

set_option maxHeartbeats 1650000
set_option maxRecDepth 8000

theorem crossing_binary_summary :
    strip crossing = ([[(10,true),(11,true)],[(10,true),(13,true)],[(12,true),(13,true)]],[]) := by
  decide +kernel

theorem crossing_rejects_old_assignment : (strip crossing).1.eval chosen = false := by
  rw [crossing_binary_summary]
  decide +kernel

def guardedCrossing : List Wire :=
  [(some (10,true),(0,2)),(some (11,true),(2,1)),
   (some (12,true),(0,3)),(some (13,true),(3,1)),(some (14,true),(2,3))]

theorem guarded_crossing_stays : ports guardedCrossing = [] := by
  decide +kernel

private def witnessBit (k : Nat) : Assignment := fun i => i == 11 || i == 12 || i == k

private def accepts (ws : List Wire) (a : Assignment) : Bool := !clash (active ws (enabled a))

private theorem accepts_exact (ws : List Wire) (a : Assignment) : accepts ws a = true ↔ Feasible ws a := by
  unfold accepts Feasible
  simp only [Bool.not_eq_true',Bool.eq_false_iff]
  exact not_congr (clash_exact _)

theorem guarded_crossing_majority_failure : ¬ MajorityClosed (Feasible guardedCrossing) := by
  intro closed
  let a := witnessBit 10
  let b := witnessBit 13
  let c := witnessBit 14
  have left : Feasible guardedCrossing a := (accepts_exact ..).mp (by decide +kernel)
  have middle : Feasible guardedCrossing b := (accepts_exact ..).mp (by decide +kernel)
  have right : Feasible guardedCrossing c := (accepts_exact ..).mp (by decide +kernel)
  have bad : accepts guardedCrossing (fun i => majority (a i) (b i) (c i)) = false := by
    decide +kernel
  exact Bool.noConfusion (bad.symm.trans ((accepts_exact ..).mpr (closed a b c left middle right)))

theorem guarded_crossing_no_binary_projection (g : CNF Nat) (visible : List Nat)
    (binary : ∀ r ∈ g, r.length ≤ 2) :
    ¬ ∀ a, Feasible guardedCrossing a ↔ Projects g visible a := by
  intro meaning
  apply guarded_crossing_majority_failure
  intro a b c ha hb hc
  exact (meaning _).mpr (BinaryCoreSummary.projected_majority g visible binary a b c
    ((meaning _).mp ha) ((meaning _).mp hb) ((meaning _).mp hc))

end CanonicalResidual.PhaseJoin.GuardPathProjection.BypassRegions.Controls
