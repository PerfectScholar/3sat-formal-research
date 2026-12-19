import ResidualOppositeBinarySeparatedQuietReplay
import ResidualOppositeBinarySettleBasisControls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance
open CanonicalResidual.OppositeBinaryBalance.Separated
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl smallControl)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin (encoded)

def replay1348Case (tag : String) (f : CNF Nat) : IO Unit := do
  let io ← IO.getStdout
  let q := exteriorOnly f
  let bank := Feedback.catalogue q.2
  let start ← IO.monoMsNow
  io.putStrLn s!"{tag} names={q.2.distinctVars.length} rows={q.2.length} candidates={bank.length}"
  io.flush
  let gate := replayGate q
  let ready ← IO.monoMsNow
  io.putStrLn s!"{tag} gate={gate} elapsed_ms={ready-start}"
  io.flush
  if gate then
    let mut checked := 0
    let mut offered := #[]
    for t in bank do
      if replayOffer q t then offered := offered.push t
      checked := checked + 1
      if checked % 200 == 0 then
        let now ← IO.monoMsNow
        io.putStrLn s!"{tag} checked={checked} offers={offered.size} elapsed_ms={now-ready}"
        io.flush
    let now ← IO.monoMsNow
    io.putStrLn s!"{tag} finished checked={checked} offers={offered.toList} elapsed_ms={now-ready}"
    io.flush

def main (args : List String) : IO Unit := do
  if args.contains "small" then
    replay1348Case "small-negative" (smallControl false)
    replay1348Case "small-positive" (smallControl true)
  else
    replay1348Case "wide-negative" (encoded (sourceControl false))
