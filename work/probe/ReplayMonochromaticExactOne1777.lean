import ResidualMonochromaticExactOneRecoveryNative

namespace CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.Replay

open Cslib.Logic.PL Cslib.Complexity SemanticSupport
open PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.AffineSource

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

private def live : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def impossible : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,true),(1,true),(3,true)],
   [(0,true),(2,true),(3,true)],[(1,true),(2,true),(3,true)]]

private def packed (p : CNF Nat) : CNF Nat :=
  (pad (LinearEncoding.reduce (toEUThreeSAT p))).dedup

theorem compact_controls :
    (rebuild live).length = 245 ∧ (rebuild impossible).length = 980 ∧
    solveRecovered (packed live) = some true ∧
    solveRecovered (packed impossible) = some false := by
  have first : recoverPositive (packed live) = some live := recover_compiled (by decide +kernel)
  have second : recoverPositive (packed impossible) = some impossible := recover_compiled (by decide +kernel)
  refine ⟨rebuilt_length (by decide +kernel) (by decide +kernel),
    rebuilt_length (by decide +kernel) (by decide +kernel),?_,?_⟩
  · rw [solveRecovered,first]
    change ComponentReadout.solve (fromPositive live) = some true
    decide +kernel
  · rw [solveRecovered,second]
    change ComponentReadout.solve (fromPositive impossible) = some false
    decide +kernel

theorem refuses_other_input : recoverPositive ([[]] : CNF Nat) = none := by
  decide +kernel

theorem disjunction_loses_exactness :
    PositiveOneInExactThreeSATThree.syntaxCheck impossible = true ∧
    impossible.Satisfiable ∧ ¬ impossible.OneSatisfiable := by
  refine ⟨by decide +kernel,⟨fun _ => true,by decide +kernel⟩,?_⟩
  intro yes
  have recovered : recoverPositive (packed impossible) = some impossible := recover_compiled (by decide +kernel)
  exact Bool.false_ne_true ((solveRecovered_exact compact_controls.2.2.2).mpr ((recover_sat recovered).mpr yes))

end CanonicalResidual.MonochromaticLinearPadding.Recovery.ExactOne.Replay
