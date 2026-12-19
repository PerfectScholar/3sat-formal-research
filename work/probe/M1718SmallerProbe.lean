import ResidualWidePairIndexedProbing

open Cslib.Logic.PL
open CanonicalResidual.WidePairSupport

def smallInput : CNF Nat := [[(0,true),(2,false)],[(0,true),(3,false)],[(4,false),(5,false)],[(5,false),(6,false)],
  [(1,true),(2,true),(3,true)],[(0,false),(1,false),(4,true)],[(1,true),(4,true),(5,true)],
  [(1,true),(5,true),(6,true)],[(1,true),(4,true),(6,true)]]

#eval do
  let direct := Capacity.inspect smallInput
  let indexed := IndexedProbing.tryBatch smallInput
  IO.println s!"Seven-label direct entry: {direct}; singleton batch: {indexed}"
  if direct == none && indexed == some true then
    IO.println s!"Seven-label full feedback entry: {ConditionalCapacity.Feedback.decideCNF 0 0 smallInput}"
