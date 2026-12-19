import ResidualImplicationSyndromeScaffoldModNinePairHullReplay

namespace CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.Probe1703

open Cslib.Logic.PL
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected
open CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Differences
open Barrier (render)

def check (name : String) (raw : CNF Nat) : IO Unit := do
  let some bank := discover raw | throw (IO.userError "missing bank")
  let some plain := ZeroSums.bankFor raw | throw (IO.userError "missing original bank")
  let related := ZeroSums.links bank
  let rewritten := SignedQuotient.contract (SignedQuotient.buildPlan (related,[])) (raw ++ related)
  IO.println s!"{name}, old links {repr (ZeroSums.links plain)}, projected links {repr related}, names {raw.distinctVars.length}/{rewritten.distinctVars.length}, prior zero-sum entry {repr (ZeroSums.decideCNF 0 0 raw)}, projected pair fallback {repr (decideCNF 0 0 rewritten)}"

#eval check "invisible" (render Replay.invisible)
#eval check "matched" (render Replay.matched)
end CanonicalResidual.ImplicationSyndrome.SharedFrame.LeafMessages.History.Scaffold.Periods.Counting.Nine.Projection.Closure.PairHull.Probe1703
