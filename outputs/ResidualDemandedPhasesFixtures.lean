import ResidualDemandedPhasesNative
import ResidualTwoTerminalHardNative

/-! One outside-compatible phase can remain tractable or expose the hard region. -/
namespace CanonicalResidual.DemandedPhases

open Cslib.Logic.PL

private def arms (n : Nat) : Input :=
  let packets : CNF Nat := (List.range n).flatMap fun i =>
    [[(0,false),(2,true),(i+3,true)],[(1,false),(2,false),(i+3,false)]]
  ([(0,true)] :: [(1,true)] :: packets,((0,1),2 :: (List.range n).map (·+3)))

#guard TwoTerminal.checkLayout true (arms 16).1 (arms 16).2
#guard !(TwoTerminal.valid 4 (arms 16).1 (arms 16).2)
#guard demanded (arms 16) = [(true,true)]
#guard (innerPhase (arms 16) (true,true)).all (fun r => decide (r.length ≤ 2))
#guard solve (arms 3) = some true

private def pinnedCenter (n : Nat) : Input := ([(2,true)] :: (arms n).1,(arms n).2)

#guard solve (pinnedCenter 16) = some true

private def pinnedHard : Input :=
  let f : CNF Nat := [[(10,true),(11,true),(12,true)]]
  (TwoTerminalHardPhase.forceZero f,(TwoTerminalHardPhase.terminals,TwoTerminalHardPhase.interior f))

#guard TwoTerminal.checkLayout true pinnedHard.1 pinnedHard.2
#guard demanded pinnedHard = [(false,false)]
#guard finishUnits (innerPhase pinnedHard (false,false)) = none
#guard solve pinnedHard = none

#guard finishUnits [[(0,true)],[(0,false)],[(1,true),(2,true),(3,true)]] = some false

end CanonicalResidual.DemandedPhases
