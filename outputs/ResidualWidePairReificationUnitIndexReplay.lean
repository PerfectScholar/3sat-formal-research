import ResidualWidePairReificationUnitIndex
import ResidualWidePairReificationConditioningReplay

namespace CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex.Replay

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open TwoClauseConsequences (denial)
open TwoWideBinaryClosure.Cached (Family)
open CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay (input target)

set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

private def toyScope : Clause Nat := [(1,true),(5,true),(1,false),(6,false),(3,true)]
private def toyEdges : Family := [((1,true),(6,false)),((5,true),(3,true))]
private def conflictPins : Clause Nat := [(1,true),(1,false),(3,true),(3,true)]
private def reversedPins : Clause Nat := [(1,false),(1,true),(3,true),(3,true)]

theorem last_pin_cannot_override : value conflictPins 1 = some true ∧ value reversedPins 1 = some false := by
  decide +kernel

private def toyOld (pins : Clause Nat) : Clause Nat :=
  sourceUnits ((blocks toyScope toyEdges).restrictList pins)

private def toyNew (pins : Clause Nat) : Clause Nat := scan (toyScope,adjacency toyScope toyEdges) pins

theorem repeated_pins_preserve_packet :
    toyNew conflictPins = toyOld conflictPins ∧ toyNew reversedPins = toyOld reversedPins := by
  exact ⟨scan_exact ..,scan_exact ..⟩

def verify : IO Unit := do
  let prepared := cache input
  let pins := denial target
  let extra := scan prepared pins
  let old := sourceUnits ((compile input).restrictList pins)
  let ordinary := sourceUnits (input.restrictList pins)
  let answers := inspectBatch input [target,[(0,false)],target]
  let work := (pairTests prepared.1 pins,prepared.1.length ^ 2)
  if ordinary ++ extra != old || !extra.contains (1,true) || answers[0]? != some (some true) ||
      answers[2]? != answers[0]? || work != (22,144) || toyNew conflictPins != toyOld conflictPins ||
      toyNew reversedPins != toyOld reversedPins || toyNew conflictPins == toyNew reversedPins then
    throw (IO.userError s!"Unexpected indexed branch replay: {repr (extra,answers,work)}")
  IO.println s!"Indexed ban units: {repr extra}; branch batch: {repr answers}"
  IO.println s!"Eligible ordered pair tests / full ordered pair count: {work.1} / {work.2}"
  IO.println s!"Duplicate and conflicting pin controls: {repr (toyNew conflictPins,toyNew reversedPins)}"

#eval verify

end CanonicalResidual.WidePairSupport.Reification.Conditioning.UnitIndex.Replay
