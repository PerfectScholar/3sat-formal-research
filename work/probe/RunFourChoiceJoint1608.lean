import ReplayFourChoiceJoint1608
open CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Replacement.JointRefutation.Tests

#eval do
  let triangle := triangleProbe
  let path := pathProbe
  let centre := wheelProbe
  if triangle != (true,true,1,1) || path != (false,0) || centre != (false,true) then
    throw (IO.userError s!"Unexpected replay outcomes: {repr (triangle,path,centre)}")
  IO.println s!"{repr triangle}"
  IO.println s!"{repr path}"
  IO.println s!"{repr centre}"
