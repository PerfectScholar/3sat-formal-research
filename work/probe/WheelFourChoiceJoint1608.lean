import ReplayFourChoiceJoint1608
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation.Tests

#eval do
  let previous := solveWithReplacement wheel
  let current := solveWithJointRefutation wheel
  IO.println s!"wheel lookup: {repr (previous,current)}"
  if current != some false then
    throw (IO.userError "The joint entry should reject the three-colour wheel.")
