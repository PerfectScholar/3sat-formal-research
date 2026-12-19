import ResidualImplicationSyndromeScaffoldModNineSignedTriplesReplay
import ResidualTwoClauseBinaryConsequencesNative

namespace CanonicalResidual.Probe1704
open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope
open CanonicalResidual.SemanticSupport.SplitPath.BinaryAutarky.BinaryDomain
open ImplicationCover (base)
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.SignedTriples.Replay
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Barrier (render)

def compare (f : CNF Nat) : IO Unit := do
  let mut learned : CNF Nat := []
  IO.println s!"One-pass portfolio {repr (TwoClauseConsequences.attempt f)}"
  for i in List.range 6 do
    let extended := f ++ learned
    let binary := base extended
    let bm := GuardImplicationTable.build binary
    let fresh := (TwoClauseConsequences.learned extended).dedup
    let units := fresh.filter (fun r => r.length == 1)
    IO.println s!"Round {i}, binary contradiction {repr bm.1}, added {fresh.length}, units {repr units}"
    if fresh.isEmpty then break
    learned := (learned ++ fresh).dedup

#eval compare (render withoutBridge)

end CanonicalResidual.Probe1704
