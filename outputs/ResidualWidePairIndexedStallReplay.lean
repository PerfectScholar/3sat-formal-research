import ResidualWidePairIndexedStall
import ResidualWidePairIndexedStallFano

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

open Cslib.Logic.PL
open Reification.Conditioning.UnitIndex (cache inspectWith)

def verify (name : String) (f : CNF Nat) (rows : Nat) : IO Unit := do
  let table := cache f
  let records := (catalogue f).map fun q => (q,inspectWith table (f,q))
  if f.length != rows || records.length != 14 then
    throw (IO.userError s!"{name}: unexpected row or query count")
  if let some reply := records.find? (fun entry => entry.2.isSome) then
    throw (IO.userError s!"{name}: definite singleton verdict {repr reply}")
  let direct := Capacity.inspect f
  if direct.isSome then throw (IO.userError s!"{name}: direct verdict {repr direct}")
  IO.println s!"{name}: {f.length} rows, direct undecided, all {records.length} singleton queries undecided"

#eval verify "Fano (UNSAT)" full 14
#eval verify "Punctured Fano (SAT)" punctured 12

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.Fano

