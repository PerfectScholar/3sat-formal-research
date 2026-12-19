import ModThreePairMasksHornFastNative
import ReplayPrimeHorn1738

namespace CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold.Replay

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Padding (Gadget)
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Raw
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks
open Bucket.Sweep.Replay (coreCase)

set_option maxHeartbeats 2300000

private def four : Row := ⟨[1,1,1,1],0⟩
private def five : Row := ⟨[1,1,1,1,1],0⟩

theorem blocks_at_four_and_five :
    directRow four = [[]] ∧ directRow five = [[]] ∧
      (∀ m,¬ MeetClosed 4 four m) ∧ (∀ m,¬ MeetClosed 5 five m) := by
  refine ⟨by decide +kernel,by decide +kernel,?_,?_⟩
  · exact wide_not_meet (by rfl) (by decide +kernel)
  · exact wide_not_meet (by rfl) (by decide +kernel)

theorem wide_still_satisfiable : Peel.Accepts 4 [four] ∧ fast [four] = none := by
  have width : Width 4 [four] := by simp [Width,four]
  refine ⟨⟨fun _ => false,?_⟩,?_⟩
  · intro r hr
    have eq := List.mem_singleton.mp hr
    subst r
    decide +kernel
  · rw [fast_agrees width]
    cases hit : solveRows [four] with
    | none => rfl
    | some b =>
      have small := solveRows_needs_three width hit four (by simp)
      exact ((show ¬ (support four).length ≤ 3 by decide +kernel) small).elim

theorem forced_units_and_bad_residue :
    directRow Prime.Replay.plain = [[(0,true)],[(1,false)],[(2,false)]] ∧
      directRow Prime.Replay.flipped = [[(0,false)],[(1,true)],[(2,false)]] ∧
      directRow ⟨[2,1,1],1⟩ = [[(0,false)],[(1,true)],[(2,true)]] ∧
      directRow ⟨[2,1,1],0⟩ = [[]] := by
  decide +kernel

theorem sparse_mask_dense_replay : fast Prime.Replay.cycleForms = some true := by
  rw [fast_agrees (show Width 9 Prime.Replay.cycleForms by simp [Width,Prime.Replay.cycleForms])]
  exact Prime.Replay.horn_resolves

theorem raw_prior_decision_retained (g : Gadget) (k cap : Nat) :
    Packet.Horn.decide g k cap (FeedbackPadding.pad (compress g (Packet.pack coreCase))) = some true :=
  Packet.Horn.decide_retains (Bucket.Relative.Replay.raw_core_solved g k cap)

end CanonicalResidual.ModThreeDense.PairMasks.Prime.Threshold.Replay
