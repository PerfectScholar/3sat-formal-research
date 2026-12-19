import ResidualWidePairCapacityBareScan
import ResidualWidePairBareSingleton
import ResidualWidePairIndexedStallFano

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare.Replay

open Cslib.Logic.PL
open IndexedProbing.Closure.Fano (full punctured)

def twoRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

def repeatedName : CNF Nat := [[(0,true),(0,false),(1,true)]]

example : (pureCheck full && polarityWedge full) = true := by decide +kernel
example : (pureCheck punctured && polarityWedge punctured) = true := by decide +kernel
example : pureCheck twoRows = true ∧ polarityWedge twoRows = false := by decide +kernel
example : pureCheck repeatedName = false := by decide +kernel

def verify : IO Unit := do
  let complete := guardedInspect full
  let missing := guardedInspect punctured
  let positive := guardedInspect twoRows
  let impure := guardedInspect repeatedName
  if complete.isSome || missing.isSome || positive != some true || impure != some true then
    throw (IO.userError s!"Unexpected raw capacity verdicts: {repr (complete,missing,positive,impure)}")
  IO.println "Both Fano controls use the polarity shortcut. A two-clause source without a repeated polarity returns SAT."
  IO.println "An input with a repeated variable bypasses the shortcut and still returns SAT."

#eval verify

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.Bare.Replay

