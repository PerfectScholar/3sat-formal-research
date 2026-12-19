import ReplayFourChoicePair1609

open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.PairLearning.Tests

#eval do
  let current := solveWithPairLearning (splitRim false)
  IO.println s!"new entry: {repr current}"
  if current != some true then
    throw (IO.userError "The pair-learning entry should accept the split rim.")
