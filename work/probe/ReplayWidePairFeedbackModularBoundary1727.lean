import ResidualWidePairFeedbackModularBoundary
import ReplayWidePairFeedbackBoundary1726

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.ModularBoundary.Replay

open Cslib.Logic.PL
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold
open Periods.Counting
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree

set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

private def padded : CNF Nat := pad FeedbackPadding.Replay.small
private def packet : CNF Nat := Periods.Barrier.render [(40,41,42)]

theorem modular_bank_empty :
    Nine.Projection.Closure.PairHull.discover padded = some [] := by
  decide +kernel

theorem control_recovers_packet : Periods.Counting.recover packet = [(40,41,42)] := by
  decide +kernel

theorem sat_unsat_same_backend (g : Padding.Gadget) (k cap : Nat) :
    (reduce g []).Satisfiable ∧ ¬ (reduce g [[]]).Satisfiable ∧
      IndexedProbing.Closure.decideCNF k cap (reduce g []) = Periods.decideCNF k cap (reduce g []) ∧
      IndexedProbing.Closure.decideCNF k cap (reduce g [[]]) = Periods.decideCNF k cap (reduce g [[]]) := by
  obtain ⟨yes,no,_,_⟩ := FeedbackPadding.Replay.matched_images g
  exact ⟨yes,no,reduce_hits_periods g [] k cap,reduce_hits_periods g [[]] k cap⟩

#eval ((Nine.Projection.Closure.PairHull.discover padded).map List.length, (Periods.Counting.recover packet).length)

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.ModularBoundary.Replay

