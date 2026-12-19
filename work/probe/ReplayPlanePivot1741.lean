import ResidualScopeGuardStarTriangleFreePacketHorn
import ModThreePairMasksPlanePivotBarrier
import ReplayPairBucketRelative1737

namespace CanonicalResidual.ModThreeDense.PairMasks.PlanePivot.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)

set_option maxHeartbeats 4800000
set_option maxRecDepth 22000

def twoLines : List Rule := [((1,0),0),((1,0),1),((0,1),0)]

theorem three_rules_to_two : project twoLines = some [((1,0),0),((1,2),2)] := by
  decide +kernel

def input : System :=
  [⟨[1,1,1,0,0],1⟩,⟨[1,1,1,0,0],0⟩,⟨[1,0,0,1,1],1⟩,⟨[1,1,1,1,1],1⟩]

def compressed : System := [⟨[0,1,1,0,0],0⟩,⟨[0,0,0,1,1],0⟩,⟨[0,1,1,2,2],2⟩]

theorem chosen_plane :
    Bucket.boundary 5 0 (Peel.owners input 0) = [1,2,3,4] ∧
      ParallelPivot.choose 5 input = none ∧ choose 5 input = some 0 ∧
      plan input 0 = some compressed := by
  decide +kernel

private theorem horn_miss : Prime.Threshold.fast input = none := by
  have size : Width 5 input := by simp [Width,input]
  rw [Prime.Threshold.fast_agrees size]
  cases hit : Prime.solveRows input with
  | none => rfl
  | some b =>
    have cap := Prime.Threshold.solveRows_needs_three size hit ⟨[1,1,1,1,1],1⟩ (by simp [input])
    exact ((show ¬ (Prime.support ⟨[1,1,1,1,1],1⟩).length ≤ 3 by decide +kernel) cap).elim

theorem prior_missing : Prime.finishTrimmed 5 input = none := by
  have relative : Bucket.Relative.finishTrimmed 5 input = none := by decide +kernel
  have rankOne : ParallelPivot.solve 5 input = none := by decide +kernel
  simp [Prime.finishTrimmed,Prime.finishLocal,relative,horn_miss,rankOne]

theorem dense_entry_decides : Prime.finish 5 input = some true := by
  have initially : PairMasks.verdict input = none := by decide +kernel
  have noPrivate : Peel.trim 5 input = input := by decide +kernel
  have reducedAccepted : finish 5 compressed = some true := by decide +kernel
  have new : solve 5 input = some true := by
    simp [solve,chosen_plane.2.2.1,chosen_plane.2.2.2,reducedAccepted]
  simp [Prime.finish,initially,noPrivate,Prime.finishThroughPlane,prior_missing,new]

def crossBoard : System := [⟨[1,1,1,0,0],1⟩,⟨[1,0,0,1,1],1⟩]

theorem cross_reads_two_independent_directions :
    basis 0 crossBoard = some ([0,1,1,0,0],[0,0,0,1,1]) ∧
      pack 0 ([0,1,1,0,0],[0,0,0,1,1]) crossBoard = some Barrier.cross ∧
      plan crossBoard 0 = none := by
  decide +kernel

private theorem cross_cube : ∀ (x : Barrier.Triple) (last : Bool),
    admitted Barrier.cross (Barrier.boundary x last) = true ↔
      ∃ b : Bool,(crossBoard.all (fun r => value r (bit b :: Barrier.word x last) != 2)) = true := by
  decide +kernel

theorem no_affine_system_for_cross_boundary :
    ¬ ∃ out : System,Width 4 out ∧ ∀ (x : Barrier.Triple) (last : Bool),
      (∀ r ∈ out,value r (Barrier.word x last) ≠ 2) ↔
        ∃ b : Bool,∀ r ∈ crossBoard,value r (bit b :: Barrier.word x last) ≠ 2 := by
  rintro ⟨out,size,model⟩
  apply Barrier.no_boundary_representation
  refine ⟨out,size,fun x last => (model x last).trans ?_⟩
  rw [cross_cube]
  simp only [List.all_eq_true,bne_iff_ne]

theorem raw_prior_decision_retained (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

end CanonicalResidual.ModThreeDense.PairMasks.PlanePivot.Replay
