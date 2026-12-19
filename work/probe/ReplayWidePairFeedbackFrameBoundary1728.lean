import ResidualWidePairFeedbackFrameBoundary
import ReplayWidePairFeedbackBoundary1726

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.FrameBoundary.Replay

open Cslib.Logic.PL
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

set_option maxRecDepth 16000
set_option maxHeartbeats 2200000

theorem positive_image_declines (k cap : Nat) :
    (pad FeedbackPadding.Replay.small).Satisfiable ∧
      IndexedProbing.Closure.decideCNF k cap (pad FeedbackPadding.Replay.small) = none := by
  refine ⟨(pad_sat FeedbackPadding.Replay.small).mpr ⟨fun _ => true,by decide +kernel⟩,?_⟩
  exact recognized_declines (by decide +kernel) k cap

theorem matched_images_decline (g : Padding.Gadget) (k cap : Nat) :
    (reduce g []).Satisfiable ∧ ¬ (reduce g [[]]).Satisfiable ∧
      IndexedProbing.Closure.decideCNF k cap (reduce g []) = none ∧
      IndexedProbing.Closure.decideCNF k cap (reduce g [[]]) = none := by
  obtain ⟨yes,no,_,_⟩ := FeedbackPadding.Replay.matched_images g
  exact ⟨yes,no,reduction_declines g [] k cap,reduction_declines g [[]] k cap⟩

theorem binary_control : Periods.decideCNF 0 1 [[(0,true),(1,true)]] = some true := by
  decide +kernel

#eval (FrameBoundary.decideCNF 0 1 (pad FeedbackPadding.Replay.small),
  Periods.decideCNF 0 1 [[(0,true),(1,true)]])

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.FrameBoundary.Replay

