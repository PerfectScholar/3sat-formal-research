import ReplayFourChoicePair1609

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning.Tests

#eval do
  let apart := terminalVerdicts false
  let overlap := terminalVerdicts true
  let cut := writePair (splitRim false) [sameTerminal] 0 1 (colour 0) (colour 0)
  let reverse := writePair (splitRim false) [sameTerminal] 1 0 (colour 0) (colour 0)
  let retained := writePair (splitRim false) [sameTerminal] 0 1 (colour 0) (colour 1)
  if apart != (some false,some true) || overlap != (some false,some false) ||
      (cut,reverse,retained) != (false,false,true) then
    throw (IO.userError s!"Unexpected pair outcomes: {repr (apart,overlap,cut,reverse,retained)}")
  IO.println s!"split rim: {repr apart}"
  IO.println s!"overlapping spokes: {repr overlap}"
  IO.println s!"published pair entries: {repr (cut,reverse,retained)}"
