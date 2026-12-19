import ResidualCyclicWindowAffinePortSymmetrySolver
import ResidualCyclicWindowAffinePortSymmetryControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.PortSymmetry.Controls
open CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.RegionalFeedback.Controls (chain)

def traceMoves (s : CanonicalResidual.AffineAbsorption.State) : List (Literal Nat) := Id.run do
  let ls := s.2.flatten.dedup
  let mut q := s
  let mut trace := []
  for _ in s.2 do
    match Repair.select ls q with
    | none => break
    | some l =>
      trace := l :: trace
      q := Repair.pinAt q l
  return trace.reverse

def main : IO Unit := do
  let out ← IO.getStdout
  let unseeded := chain false false
  let old := RegionalFeedback.decideState unseeded
  let bit := Repair.movable unseeded (6,true)
  let smaller := Repair.pinAt unseeded (6,true)
  let once := RegionalFeedback.decideState smaller
  out.putStrLn s!"unseeded previous={repr old} repair=(6,true) found={bit} clauses={unseeded.2.length}->{smaller.2.length} after={repr once}"
  out.flush
  unless old.isNone && bit && smaller.2.length == 6 && once == some true do
    throw (IO.userError "expected one semantic repair to resolve the old unseeded residual")
  let passes := traceMoves unseeded
  let full := Repair.decideState unseeded
  out.putStrLn s!"automatic moves={repr passes} residual clauses={(Repair.close unseeded).2.length} result={repr full}"
  out.flush
  unless !passes.isEmpty && full == some true do
    throw (IO.userError "automatic pivot search failed to reach the prior decision entry")
  let oldCut := RegionalFeedback.offer unseeded [0]
  let newCut := offer unseeded [0]
  let projected := atCut (ProjectedCut.prepare unseeded) [0]
  out.putStrLn s!"split [0] previous={repr oldCut} repaired={repr newCut} projected={repr projected}"
  out.flush
  unless oldCut.isNone && newCut == some true && projected == some true do
    throw (IO.userError "repair did not extend the earlier split entry")
  let stillNo := Repair.decideState (chain true true)
  out.putStrLn s!"clash result={repr stillNo}"
  out.flush
  unless stillNo == some false do throw (IO.userError "repair lost a contradiction")
  let twins := cycle.any fun r => cycle.contains (r.map Std.Sat.Literal.negate)
  let allFlip := XORSAT.solve (⟨[20],true⟩ :: ⟨[21],true⟩ :: ⟨[22],true⟩ :: board cycle)
  let oneFlip := XORSAT.solve (⟨[20],true⟩ :: ⟨[21],false⟩ :: ⟨[22],false⟩ :: board cycle)
  let missed := Repair.movable oneWay (30,true)
  out.putStrLn s!"cycle syntactic twins={twins} shared flip={allFlip} single flip={oneFlip}; one-way repair discovered={missed}"
  out.flush
  unless !twins && allFlip && !oneFlip && !missed do
    throw (IO.userError "translation group control failed")
