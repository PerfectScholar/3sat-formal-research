import ModThreeResidueLocalPackets

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting
  (columns)

set_option maxHeartbeats 6800000
set_option maxRecDepth 20000

theorem phase_contrast :
    (source 0).length = 2 ∧ (source 1).length = 3 ∧ (source 2).length = 3 ∧
    ¬Allowed 0 false false false ∧ ¬Allowed 0 true true true ∧
    ¬Allowed 1 true false false ∧ ¬Allowed 2 true true false := by
  decide +kernel

#eval ([0,1,2] : List F).map fun p =>
  ((positivePacket p).length,boundaryName p 0,boundaryName p 1,boundaryName p 2)

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.LocalLift.Replay
