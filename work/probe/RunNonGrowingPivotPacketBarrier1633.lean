import ReplayNonGrowingPivotPacketBarrier1633

open CanonicalResidual.NonGrowingPivot.Overlap.PairModes
open CanonicalResidual.NonGrowingPivot.Overlap.PairModes.PacketBarrier
open Cslib.Logic.PL

def report (message : String) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn message
  out.flush

def runCase (label : String) (f : CNF Nat) : IO Unit := do
  let input := raw f
  report s!"{label}: {input.length} clauses"
  let bank := extract input
  report s!"{label}: {bank.length} extracted packets"
  let ports := Interfaces.interfaces bank
  report s!"{label}: interface widths {repr (ports.map (·.2.length))}"
  let joined := Interfaces.Wide.joined ports
  report s!"{label}: {joined.length} joined parity clauses"

def main (args : List String) : IO Unit := do
  runCase "Fano" Replay.source
  runCase "One sign flipped" Replay.flipped
  if args.contains "--verdict" then
    report s!"Fano: verdict {repr (Interfaces.Wide.attemptCNF (raw Replay.source))}"
    report s!"One sign flipped: verdict {repr (Interfaces.Wide.attemptCNF (raw Replay.flipped))}"
