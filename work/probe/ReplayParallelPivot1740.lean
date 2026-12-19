import ResidualScopeGuardStarTriangleFreePacketHorn
import ReplayPairBucketRelative1737

namespace CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)

set_option maxHeartbeats 4200000
set_option maxRecDepth 22000

def wide : System := [⟨[1,1,1,1,1,1],2⟩,⟨[2,2,2,2,2,2],2⟩]

def opposite : System := [⟨[1,1,1],0⟩,⟨[1,1,1],2⟩]

def allBlocked : System := ⟨[1,1,1,1,1,1],1⟩ :: wide

def nonparallel : System := [⟨[2,1,1],2⟩,⟨[1,2,1],2⟩]

theorem wide_first_step :
    Bucket.boundary 6 0 (Peel.owners wide 0) = [1,2,3,4,5] ∧
      choose 6 wide = some 0 ∧ step 6 wide = [⟨[0,1,1,1,1,1],2⟩] ∧ trim 6 wide = [] := by
  decide +kernel

private theorem wide_horn_miss : Prime.Threshold.fast wide = none := by
  have width : Width 6 wide := by simp [Width,wide]
  rw [Prime.Threshold.fast_agrees width]
  cases hit : Prime.solveRows wide with
  | none => rfl
  | some b =>
    have small := Prime.Threshold.solveRows_needs_three width hit (wide.headD ⟨[],0⟩) (by simp [wide])
    exact ((show ¬ (Prime.support (wide.headD ⟨[],0⟩)).length ≤ 3 by decide +kernel) small).elim

theorem wide_decides_after_projection :
    Prime.finishLocal 6 wide = none ∧ Prime.finishTrimmed 6 wide = some true := by
  have missed : Bucket.Relative.finishTrimmed 6 wide = none := by decide +kernel
  have old : Prime.finishLocal 6 wide = none := by simp [Prime.finishLocal,missed,wide_horn_miss]
  refine ⟨old,?_⟩
  rw [Prime.finishTrimmed,old]
  change solve 6 wide = some true
  rw [solve,wide_first_step.2.2.2]
  decide +kernel

theorem wide_dense_entry : Prime.finish 6 wide = some true := by
  have noPairs : PairMasks.verdict wide = none := by decide +kernel
  have noPrivate : Peel.trim 6 wide = wide := by decide +kernel
  simp [Prime.finish,noPairs,noPrivate,Prime.finishThroughPlane,wide_decides_after_projection.2]

theorem opposite_uses_same_projection :
    Prime.Threshold.directChecks opposite =
      [[(0,false)],[(1,false)],[(2,false)],[(0,true)],[(1,true)],[(2,true)]] ∧
      choose 3 opposite = some 0 ∧ step 3 opposite = [⟨[0,1,1],2⟩] ∧ solve 3 opposite = some true := by
  decide +kernel

theorem full_residue_set_refutes :
    step 6 allBlocked = [⟨[0,0,0,0,0,0],1⟩] ∧ solve 6 allBlocked = some false := by
  decide +kernel

theorem distinct_tails_remain :
    choose 3 nonparallel = none ∧ trim 3 nonparallel = nonparallel ∧ solve 3 nonparallel = none := by
  decide +kernel

theorem raw_prior_decision_retained (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

end CanonicalResidual.ModThreeDense.PairMasks.ParallelPivot.Replay
