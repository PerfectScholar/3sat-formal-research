import K33Coverage

namespace CanonicalResidual.Coverage.FourColumnTwoRows

open Cslib.Logic.PL ProjectionWidth SemanticSupport
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

def shortCore : CNF Nat := ChoiceHelly.forbidColors 0 1 false
def rows : CNF Nat := (List.range 2).map ChoiceHelly.row
def formula : CNF Nat := shortCore ++ rows

theorem entry_is_decided : ChoiceRelaxation.solve 1 formula = some true := by
  have step : ChoiceLearning.advance 1 formula = formula := by decide +native
  have stable : ∀ n, (ChoiceLearning.advance 1)^[n] formula = formula := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,step]
  have run : PinnedMatching.probeWith ChoiceRelaxation.preferred formula [] = some false := by
    decide +native
  simpa [ChoiceRelaxation.solve,PinnedMatching.solveWith,ChoiceLearning.saturate,stable] using
    congrArg (Option.map (! ·)) run

end CanonicalResidual.Coverage.FourColumnTwoRows
