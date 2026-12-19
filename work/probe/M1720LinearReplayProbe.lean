import ResidualWidePairIndexedClosure
import ResidualHornPairLinearFixtures

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.LinearReplayProbe

open Cslib.Logic.PL
open CanonicalResidual.HornPair (exampleSat exampleUnsat)
open Reification.Conditioning.UnitIndex (cache inspectWith)

set_option maxHeartbeats 0
set_option maxRecDepth 20000

def runOne (label : String) (f : CNF Nat) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn s!"{label}: {f.length} rows, {f.numVars} names, direct verdict {repr (Capacity.inspect f)}"
  out.flush
  let table := cache f
  let mut count := 0
  for q in catalogue f do
    let result := inspectWith table (f,q)
    count := count + 1
    if result.isSome || count % 8 == 0 then
      out.putStrLn s!"{label}, {count}: {repr (q,result)}"
      out.flush
    if result.isSome then
      throw (IO.userError "First definite singleton verdict")
  out.putStrLn s!"{label}: all {count} singleton queries abstained"
  out.flush

#eval runOne "UNSAT" exampleUnsat
#eval runOne "SAT" exampleSat

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.LinearReplayProbe

