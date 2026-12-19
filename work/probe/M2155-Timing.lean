import ResidualBinarySaturationIncremental
import ResidualLinearTwoPinRingControls
import ResidualHornPairLinearFixtures

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual
open CanonicalResidual.LocalBinary

private def prior (f : CNF Nat) : Bool := !TwoSAT.solve (LocalBinary.saturate f).1

private def timed (label : String) (method : CNF Nat → Bool) (f : CNF Nat) : IO Unit := do
  let t ← IO.monoMsNow
  let result := method f
  let u ← IO.monoMsNow
  IO.println s!"{label} {result} {u - t}ms"
  (← IO.getStdout).flush

def main : IO Unit := do
  let runPins := CanonicalResidual.LinearTwoPinMinimum.Ring.Controls.pins
  let bad := (CanonicalResidual.LinearTwoPinMinimum.Ring.Controls.fixture false).restrictList runPins
  let sat := (CanonicalResidual.LinearTwoPinMinimum.Ring.Controls.fixture true).restrictList runPins
  let linear := HornPair.exampleUnsat.restrictList [(0,true),(2,false)]
  timed "ring UNSAT cached" Incremental.rejects bad
  timed "ring SAT cached" Incremental.rejects sat
  timed "81-clause branch cached" Incremental.rejects linear
  timed "ring UNSAT prior" prior bad
  timed "ring SAT prior" prior sat
  timed "81-clause branch prior" prior linear
