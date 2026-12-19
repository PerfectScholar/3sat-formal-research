import ResidualWidePairReificationConditioningReplay
import ResidualTwoWideBinaryClosureCached

open CanonicalResidual
open CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay (input)

#eval do
  IO.println s!"Retained predecessor on the switch board: {TwoWideBinaryClosure.Cached.decideCNF 0 0 input}"
