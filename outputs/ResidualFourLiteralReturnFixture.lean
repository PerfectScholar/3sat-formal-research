import ResidualFourLiteralReturnEntry
import ResidualThreeLiteralFeedbackLinear

namespace CanonicalResidual.FourLiteralReturn.Fixture

open Cslib.Logic.PL
open ThreeLiteralClosure (alphabet ordered)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.AffineFeedback.ShortResolution.LinearBarrier (closure_seed)

def source (opposes : Bool) : CNF Nat :=
  [[(0,true),(1,true),(4,true)],[(4,false),(2,true),(3,true)],
    [(5,true),(0,!opposes),(3,true)],[(5,false),(2,true),(1,true)]]

def target (opposes : Bool) : Clause Nat :=
  ordered (alphabet (source opposes)) [(1,true),(2,true),(3,true)]

theorem same_shape : (source false).map (List.map Prod.fst) = (source true).map (List.map Prod.fst) := rfl

theorem source_linear (opposes : Bool) : HornPair.LinearThree (source opposes) := by
  unfold HornPair.LinearThree
  cases opposes <;> decide +kernel

theorem target_recovered : target true ∈ recover (source true) ∧ recover (source false) = [] := by
  decide +kernel

theorem target_absent_from_three_closure : target true ∉ ThreeLiteralClosure.closure (source true) := by
  rw [closure_seed (source_linear true)]
  decide +kernel

end CanonicalResidual.FourLiteralReturn.Fixture
