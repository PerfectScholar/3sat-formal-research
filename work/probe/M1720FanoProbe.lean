import ResidualWidePairIndexedClosure

namespace CanonicalResidual.WidePairSupport.IndexedProbing.Closure.FanoProbe

open Cslib.Logic.PL
open Reification.Conditioning.UnitIndex (cache inspectWith)

def lines : List (List Nat) :=
  [[0,1,2],[0,3,4],[0,5,6],[1,3,5],[1,4,6],[2,3,6],[2,4,5]]

def represent (geometry : List (List Nat)) : CNF Nat :=
  geometry.flatMap fun row => [row.map (fun v => (v,true)), row.map (fun v => (v,false))]

def fano : CNF Nat := represent lines
def punctured : CNF Nat := represent (lines.drop 1)

def verify (name : String) (f : CNF Nat) : IO Unit := do
  let table := cache f
  let records := (catalogue f).map fun q => (q,inspectWith table (f,q))
  if let some reply := records.find? (fun entry => entry.2.isSome) then
    throw (IO.userError s!"{name}: definite singleton verdict {repr reply}")
  let direct := Capacity.inspect f
  if direct.isSome then throw (IO.userError s!"{name}: direct verdict {repr direct}")
  IO.println s!"{name}: {f.length} rows, direct undecided, {records.length} singleton queries all undecided"

#eval verify "Fano" fano
#eval verify "Punctured Fano" punctured

end CanonicalResidual.WidePairSupport.IndexedProbing.Closure.FanoProbe

