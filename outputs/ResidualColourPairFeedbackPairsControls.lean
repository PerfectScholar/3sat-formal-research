import ResidualColourPairFeedbackPairsNative

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair.Controls

open Erase (inspect)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 8500000
set_option maxRecDepth 15000

def supportPairs : List Edge :=
  [(10,11),(10,12),(10,13),(10,14),(11,12),(12,13),(12,14)]

def bankEdges : List Edge := supportPairs.zipIdx.flatMap fun (e,i) =>
  let v := 3+i
  [(v,0),(v,1),(v,2),(v,e.1),(v,e.2)]

def splitTest (linked : Bool) : Graph :=
  (List.range 15,(if linked then [(10,12)] else []) ++ [(11,13),(11,14),(13,14)] ++ bankEdges)

theorem same_supports :
    table (inspect (splitTest true,0)) = table (inspect (splitTest false,0)) := by decide +kernel

private def probe (linked : Bool) : Erase.Pattern × CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable.Oracle :=
  let p := inspect (splitTest linked,0)
  (p,build (frame p))

theorem separate_trials_survive :
    let q := probe true
    Feedback.trial q.1 q.2 (10,true) = false ∧ Feedback.trial q.1 q.2 (11,true) = false := by decide +kernel

theorem joint_trial_separates :
    let a := probe true
    let b := probe false
    trialPair a.1 a.2 (book a.1 a.2) ((10,true),(11,true)) = true ∧
      trialPair b.1 b.2 (book b.1 b.2) ((10,true),(11,true)) = false := by decide +kernel

theorem joint_refutation :
    Feedback.attempt (splitTest true,0) = none ∧
      answerGraph (splitTest true) = some false := by decide +kernel

theorem joint_acceptance :
    Feedback.attempt (splitTest false,0) = none ∧
      answerGraph (splitTest false) = some true := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Pair.Controls
