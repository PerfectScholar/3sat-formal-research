import ResidualNonGrowingPivotThreeTableGlue

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable.Replay

open Cslib.Logic.PL

set_option maxHeartbeats 3800000
set_option maxRecDepth 14000

def positive (x y : Nat) : TwoShared.Pair := ((x,true),(y,true))

def paired (x y start : Nat) (sign : Bool) : Bank :=
  [(positive (start+1) (start+2),positive x start),
   (positive (start+1) (start+2),((y,sign),(start,true)))]

def sample (sign : Bool) : Bank :=
  [(positive 0 1,positive 2 3)] ++ paired 0 1 4 true ++ paired 0 2 7 sign

def mixedEquationCount (b : Bank) : Nat :=
  (joined (interfaces b)).countP fun row => row.length == 2

#eval (((interfaces (sample true)).map fun p => p.2.length),
    mixedEquationCount (sample true),mixedEquationCount (sample false))
#eval (Interfaces.attemptCNF (encode (sample true)),Interfaces.attemptCNF (encode (sample false)),
    attemptCNF (encode (sample true)),attemptCNF (encode (sample false)))

theorem old_verdicts :
    Interfaces.attemptCNF (encode (sample true)) = none ∧
      Interfaces.attemptCNF (encode (sample false)) = some true := by
  decide +kernel

theorem mixed_survives :
    fit3 (interfaces (sample true)) = true ∧ fit3 (interfaces (sample false)) = true ∧
      mixedEquationCount (sample true) = 1 ∧ mixedEquationCount (sample false) = 1 := by
  decide +kernel

theorem raw_verdicts :
    attemptCNF (encode (sample true)) = some false ∧
      attemptCNF (encode (sample false)) = some true := by
  decide +kernel

theorem replay_answers :
    ¬ (encode (sample true)).Satisfiable ∧ (encode (sample false)).Satisfiable := by
  refine ⟨fun sat => ?_,(attemptCNF_exact raw_verdicts.2).mp rfl⟩
  exact Bool.noConfusion ((attemptCNF_exact raw_verdicts.1).mpr sat)

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.ThreeTable.Replay
