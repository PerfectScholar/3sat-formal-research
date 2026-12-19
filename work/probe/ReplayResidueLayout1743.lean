import ResidualScopeGuardStarTriangleFreePacketHorn
import ReplayPairBucketRelative1737

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Replay

open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)

set_option maxHeartbeats 4600000
set_option maxRecDepth 23000

def shared : System :=
  [⟨[1,0,1,1,1,0,0,0],0⟩,⟨[1,0,0,0,0,1,1,1],2⟩,
    ⟨[0,1,1,1,1,0,0,0],0⟩,⟨[0,1,0,0,0,1,1,1],2⟩]

def sharedSource : ResidueReadouts.Input :=
  ([[0,0,1,1,1,0,0,0],[0,0,0,0,0,1,1,1]],[((0,2),(1,1)),((0,2),(1,1))])

theorem shared_layout :
    pivots 8 shared = [0,1] ∧ scan 8 shared = some sharedSource ∧
      (ResidueReadouts.denials sharedSource).length = 4 ∧
      (ResidueReadouts.board sharedSource).length = 2 := by
  decide +kernel

private theorem no_horn : Prime.Threshold.fast shared = none := by
  have size : Width 8 shared := by simp [Width,shared]
  rw [Prime.Threshold.fast_agrees size]
  cases hit : Prime.solveRows shared with
  | none => rfl
  | some b =>
    let r : Row := ⟨[1,0,1,1,1,0,0,0],0⟩
    have seen : r ∈ shared := by simp [r,shared]
    have cap := Prime.Threshold.solveRows_needs_three size hit r seen
    exact ((show ¬ (Prime.support r).length ≤ 3 by decide +kernel) cap).elim

theorem old_entry_unresolved : Prime.finish 8 shared = none := by
  have pair : PairMasks.verdict shared = none := by decide +kernel
  have priv : Peel.trim 8 shared = shared := by decide +kernel
  have rel : Bucket.Relative.finishTrimmed 8 shared = none := by decide +kernel
  have same : ParallelPivot.solve 8 shared = none := by decide +kernel
  have plane : PlanePivot.choose 8 shared = none := by decide +kernel
  simp [Prime.finish,Prime.finishThroughPlane,Prime.finishTrimmed,Prime.finishLocal,pair,priv,rel,
    no_horn,same,PlanePivot.solve,plane]

theorem shared_decides : Prime.finishWithLayout 8 shared = some true := by
  have priv : Peel.trim 8 shared = shared := by decide +kernel
  have cert : ResidueReadouts.solve sharedSource = some true := by decide +kernel
  simp [Prime.finishWithLayout,old_entry_unresolved,priv,solve,shared_layout.2.1,cert]

theorem shared_ambient_formula_satisfiable : Peel.Accepts 8 shared :=
  (Prime.finish_with_layout_exact (show Width 8 shared by simp [Width,shared]) shared_decides).mp rfl

def overlapping : System :=
  [⟨[1,0,1,1,1,0,0,0,0],0⟩,⟨[1,0,0,0,0,0,1,1,1],2⟩,
    ⟨[0,1,1,1,0,1,0,0,0],0⟩,⟨[0,1,0,0,0,0,1,1,1],2⟩]

theorem overlap_detected :
    pivots 9 overlapping = [0,1] ∧ covered overlapping [0,1] = true ∧
      disjoint (blockList overlapping [0,1]) = false ∧ scan 9 overlapping = none := by
  decide +kernel

def ambiguous : System := [⟨[1,1,0],0⟩,⟨[0,1,1],0⟩,⟨[1,0,1],0⟩]

theorem multiple_pivots_detected :
    pivots 3 ambiguous = [0,1,2] ∧ covered ambiguous [0,1,2] = false ∧ scan 3 ambiguous = none := by
  decide +kernel

def cycle : System :=
  [⟨[1,1,0,0],0⟩,⟨[0,1,1,0],0⟩,⟨[0,0,1,1],0⟩,⟨[1,0,0,1],0⟩]

theorem an_alternative_selection_exists :
    pivots 4 cycle = [0,1,2,3] ∧ scan 4 cycle = none ∧
      covered cycle [0,2] = true ∧ disjoint (blockList cycle [0,2]) = true := by
  decide +kernel

def contradictionRows : System :=
  [⟨[1,0,0,0,1,0],1⟩,⟨[1,0,0,0,0,1],2⟩,⟨[0,1,0,0,1,0],1⟩,⟨[0,1,0,0,0,1],0⟩,
    ⟨[0,0,1,0,1,0],2⟩,⟨[0,0,1,0,0,1],2⟩,⟨[0,0,0,1,1,0],2⟩,⟨[0,0,0,1,0,1],0⟩]

theorem binary_refutation : solve 6 contradictionRows = some false := by
  decide +kernel

theorem raw_prior_decision_retained (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueLayout.Replay
