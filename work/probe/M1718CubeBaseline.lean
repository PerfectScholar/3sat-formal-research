import ResidualWidePairIndexedProbingReplay

open CanonicalResidual.WidePairSupport
open IndexedProbing.Replay (cube)

#eval do
  IO.println s!"Full feedback entry on the cube: {ConditionalCapacity.Feedback.decideCNF 0 0 cube}"
