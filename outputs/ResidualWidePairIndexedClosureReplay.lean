import ResidualWidePairIndexedClosure
import ResidualWidePairIndexedProbingReplay

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Replay

open Cslib.Logic.PL
open CanonicalResidual.WidePairSupport.IndexedProbing.Replay (cube cube_unsat positive_raw_sat)
open CanonicalResidual.WidePairSupport.Reification.Conditioning.Replay (input)

set_option maxHeartbeats 1500000
set_option maxRecDepth 15000

def verify : IO Unit := do
  let switchScan := scan input
  let switchResult := decideCNF 0 0 input
  if !switchScan.1 || switchScan.2.length != 2 || (catalogue input).length != 22 || switchResult != some true then
    throw (IO.userError s!"Unexpected switch result: {repr (switchScan,switchResult)}")
  IO.println s!"Switch: SAT after {switchScan.2.length} of {(catalogue input).length} scheduled singleton probes"
  let first := run cube 1
  let second := tick first
  if first.1 || first.2.1.isSome || first.2.2.numVars != 0 || !second.1 || second.2.1 != some false ||
      decideCNF 0 0 cube != some false then
    throw (IO.userError s!"Unexpected contraction: {repr (first,second)}")
  IO.println s!"Cube: first round contracts {cube.numVars} names to {first.2.2.numVars}; second round returns UNSAT"

#eval verify

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Replay
