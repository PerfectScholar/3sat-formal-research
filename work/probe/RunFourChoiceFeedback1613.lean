import ResidualFourChoiceCofactorFeedbackNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.Tests

open Cslib.Logic.PL

def forceOff (x y z : Nat) : CNF Nat :=
  [(false,false),(false,true),(true,false),(true,true)].map fun p =>
    [(x,false),(y,p.1),(z,p.2)]

def proper : CNF Nat :=
  [[(0,true),(1,true),(2,true)]] ++ forceOff 0 3 4 ++ forceOff 1 5 6 ++ forceOff 2 7 8

def phaseReplay : Option Bool × Option Bool × Bool × Nat × Nat :=
  let stock := prepare proper
  let first := tick stock ([],false)
  let second := tick stock first
  let g := denials first.1
  let h := denials second.1
  (binary (proper ++ g),binary (proper ++ h),
    (([0,1,2] : List Nat).all fun x => g.contains [(x,false)]),
    g.length,h.length)

#eval do
  let out := phaseReplay
  IO.println s!"phase verdicts, three old units, compact bank sizes: {repr out}"
  if out.1 != none || out.2.1 != some false || !out.2.2.1 then
    throw (IO.userError "Expected a contradiction only after feedback.")

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.ClauseInput.CofactorLearning.Feedback.Tests
