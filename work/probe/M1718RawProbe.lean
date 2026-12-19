import ResidualWidePairReificationConditioningReplay
import ResidualWidePairConditionalFeedback

open Cslib.Logic.PL
open CanonicalResidual.WidePairSupport
open CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay (input)

#eval do
  IO.println s!"Original capacity: {Capacity.inspect input}"
  IO.println s!"Full feedback entry: {ConditionalCapacity.Feedback.decideCNF 0 0 input}"
