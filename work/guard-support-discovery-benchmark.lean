import ResidualGuardSupportFoldingDiscovery

open CanonicalResidual.GuardSupport.Folding

private abbrev Signal := Nat × Bool

private def ring (n : Nat) : List (List Signal) :=
  (List.range n).map fun i => [(i,true),((i+1) % n,true)]

private def disjointTriples (n : Nat) : List (List Signal) :=
  (List.range n).map fun i => [(3*i,true),(3*i+1,true),(3*i+2,true)]

private def timeSelection (pick : List (List Signal) → Option (Pivot Signal)) (rows : List (List Signal)) :
    IO (Nat × Option (Pivot Signal)) := do
  let before ← IO.monoNanosNow
  let result := pick rows
  let after ← IO.monoNanosNow
  return (after - before, result)

private def measurePair (label : String) (rows : List (List Signal)) : IO Unit := do
  let mut oldTimes := []
  let mut newTimes := []
  let mut found := false
  for i in List.range 5 do
    let (old, new) ← if i % 2 = 0 then do
      let old ← timeSelection choose rows
      let new ← timeSelection chooseDirect rows
      pure (old, new)
    else do
      let new ← timeSelection chooseDirect rows
      let old ← timeSelection choose rows
      pure (old, new)
    if old.2 != new.2 then throw (IO.userError s!"selector mismatch on {label}")
    oldTimes := old.1 :: oldTimes
    newTimes := new.1 :: newTimes
    found := old.2.isSome
  let n := rows.flatten.length
  IO.println s!"{label}, L={n}, candidates={n^3}, found={found}, old_ns={oldTimes.reverse}, direct_ns={newTimes.reverse}"

def main : IO Unit := do
  measurePair "ring-24" (ring 24)
  measurePair "disjoint-triples-16" (disjointTriples 16)
  measurePair "ring-48" (ring 48)
  measurePair "disjoint-triples-32" (disjointTriples 32)
