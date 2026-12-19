import ResidualImplicationSyndromeScaffoldDifferences
import ResidualImplicationSyndromeScaffoldCountingReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.Replay

open Cslib.Logic.PL
open Barrier (Triple render)

set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def twoOffsets : List Triple := [(0,1,2),(0,1,3),(0,1,4),(2,3,5)]

theorem twoOffsets_sat : (render twoOffsets).Satisfiable := by
  refine ⟨fun v => (v == 0) || (v == 5),(boolean_exact twoOffsets _).mpr ?_⟩
  simp [Models,twoOffsets,sumAt,fromBool]

def verify : IO Unit := do
  let stuck := render Counting.Replay.missed
  let success := render twoOffsets
  let ordinary := render Counting.Replay.positive
  let fano := render Counting.Replay.fano
  let some stuckPins := learn stuck
    | throw (IO.userError "The five-triple control should have a modular model")
  let some successPins := learn success
    | throw (IO.userError "The two-offset control should have a modular model")
  let old := Counting.reject stuck
  let dead := clash stuckPins
  let verdict := decideCNF 0 0 stuck
  let next := decideCNF 0 0 success
  let expected : Clause Nat := [(2,false),(3,false),(4,false),(5,true)]
  let unrestricted := learn ordinary
  let inconsistent := learn fano
  if old || !dead || verdict != some false || next != some true ||
      successPins.length != expected.length || !expected.all successPins.contains ||
      unrestricted != some [] || inconsistent.isSome then
    throw (IO.userError s!"Difference controls: {repr (old,stuckPins,dead,verdict,successPins,next,unrestricted,inconsistent)}")
  IO.println s!"Difference controls: {repr (old,stuckPins,dead,verdict,successPins,next,unrestricted,inconsistent)}"

#eval verify

end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences.Replay
