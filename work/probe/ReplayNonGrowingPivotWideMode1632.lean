import ResidualNonGrowingPivotWideModeGlue

namespace CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 5200000
set_option maxRecDepth 15000

def paths : XORSAT.System :=
  [difference 0 5 true,difference 5 1 false,difference 1 2 true,difference 2 0 false,
   difference 3 6 false,difference 6 4 true]

def endpointPorts : List Nat := [0,1,2,3,4]

def positive (x y : Nat) : TwoShared.Pair := ((x,true),(y,true))

def paired (x y start : Nat) (s : Bool) : Bank :=
  [(positive (start+1) (start+2),positive x start),
   (positive (start+1) (start+2),((y,s),(start,true)))]

def wideSample (s : Bool) : Bank :=
  [(positive 0 1,positive 2 3),(positive 3 10,positive 11 12)] ++
    paired 0 1 4 true ++ paired 0 2 7 s

#eval output paths endpointPorts
#eval (((interfaces (wideSample true)).map fun p => p.2.length),
  ThreeTable.attemptCNF (encode (wideSample true)),ThreeTable.attemptCNF (encode (wideSample false)),
  attemptCNF (encode (wideSample true)),attemptCNF (encode (wideSample false)))

theorem representatives_share_paths :
    output paths endpointPorts = [[([1,0],true)],[([2,0],false)],[([4,3],true)]] := by
  decide +kernel

theorem genuinely_wide :
    (interfaces (wideSample true)).any (fun p => p.2.length == 4) = true ∧
      (interfaces (wideSample false)).any (fun p => p.2.length == 4) = true := by
  decide +kernel

theorem old_conflict_unresolved : ThreeTable.attemptCNF (encode (wideSample true)) = none := by
  decide +kernel

theorem raw_verdicts :
    attemptCNF (encode (wideSample true)) = some false ∧
      attemptCNF (encode (wideSample false)) = some true := by
  decide +kernel

theorem replay_answers : ¬ (encode (wideSample true)).Satisfiable ∧
    (encode (wideSample false)).Satisfiable := by
  exact ⟨fun yes => Bool.noConfusion ((attemptCNF_exact raw_verdicts.1).mpr yes),
    (attemptCNF_exact raw_verdicts.2).mp rfl⟩

end CanonicalResidual.NonGrowingPivot.Overlap.PairModes.Interfaces.Wide.Replay
