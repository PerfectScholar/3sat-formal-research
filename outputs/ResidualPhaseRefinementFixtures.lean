import ResidualPhaseRefinementNative
import ResidualTwoTerminalHardNative

/-! The selected task can be resolved in either direction with a small exact probe. -/
namespace CanonicalResidual.PhaseRefinement

open Cslib.Logic.PL
open PhaseEnvelopes (Task)

private def pinnedInput (f : CNF Nat) : ParallelProjection.Presentation :=
  (TwoTerminalHardPhase.forceZero f,[(TwoTerminalHardPhase.terminals,TwoTerminalHardPhase.interior f)])

private def satisfiableInput : CNF Nat := [[(10,true),(11,true),(12,true)]]

private def contradictoryInput : CNF Nat :=
  [false,true].flatMap fun x => [false,true].flatMap fun y =>
    [false,true].map fun z => [(10,x),(11,y),(12,z)]

private def query : Task := ((TwoTerminalHardPhase.terminals,TwoTerminalHardPhase.interior satisfiableInput),
  (false,false))

private def state : State := prepare (pinnedInput satisfiableInput)
private def askSmall (f : CNF Nat) : Bool := !(Probe.scan 7 f)

#guard ParallelProjection.openLayout (pinnedInput satisfiableInput)
#guard state.2 = [query]
#guard next state = .inr query
#guard (refine state query true).2.isEmpty
#guard next (refine state query true) = .inl true
#guard next (refine state query false) = .inl false
#guard solveWith askSmall (pinnedInput satisfiableInput) = some true
#guard solveWith askSmall (pinnedInput contradictoryInput) = some false

end CanonicalResidual.PhaseRefinement
