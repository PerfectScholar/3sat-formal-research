import ResidualColourPairChoiceFeedbackNative
import ResidualColourPairChoiceControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Controls

open Erase (inspect)
open Choice.Controls (indirectTriangle pathBank)
open CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationTable (build)

set_option maxHeartbeats 7000000
set_option maxRecDepth 12000

def weakenedTriangle : Graph :=
  (indirectTriangle.1,indirectTriangle.2.filter (· != (11,7)))

theorem matching_supports :
    table (inspect (indirectTriangle,0)) = table (inspect (weakenedTriangle,0)) := by decide +kernel

theorem indirect_first_round :
    run (inspect (indirectTriangle,0)) 1 = [(6,true),(7,true),(8,true)] := by decide +kernel

theorem indirect_next_clash :
    dead (inspect (indirectTriangle,0))
      (build (augment (inspect (indirectTriangle,0)) [(6,true),(7,true),(8,true)])) = true := by
  decide +kernel

theorem weakened_first_round :
    run (inspect (weakenedTriangle,0)) 1 = [(8,true)] := by decide +kernel

theorem indirect_refuted :
    Choice.attempt (indirectTriangle,0) = none ∧ answerGraph indirectTriangle = some false := by decide +kernel

theorem weakened_accepted :
    Choice.attempt (weakenedTriangle,0) = none ∧ answerGraph weakenedTriangle = some true := by decide +kernel

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.Feedback.Controls
