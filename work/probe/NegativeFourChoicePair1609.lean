import ReplayFourChoicePair1609

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning.Tests

#eval do
  let current := solveWithPairLearning (splitRim true)
  IO.println s!"overlap entry: {repr current}"
  if current != some false then
    throw (IO.userError "The pair-learning entry should reject the overlapping spokes.")
