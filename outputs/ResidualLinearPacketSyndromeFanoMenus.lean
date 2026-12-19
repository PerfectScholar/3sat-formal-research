import ResidualLinearPacketSyndromeClosedShape

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus

open _root_.BooleanWitnessAlgebra.Conditional.Syndrome
open SpanQuotient

set_option maxHeartbeats 9500000
set_option maxRecDepth 20000

abbrev Line := Nat × Nat × Nat

def lines : List Line := [(1,2,3),(1,4,5),(1,6,7),(2,4,6),(2,5,7),(3,4,7),(3,5,6)]

def leaf (i : Nat) : Nat := 8+i

def middle (v : Nat) : Nat := 14+v

def lineMenus (flip : Bool) (r : Line) (i : Nat) : Menus :=
  [(((r.1,r.2.1),(!flip) || i != 0),((leaf i,r.2.2),true)),
   (((r.1,leaf i),false),((r.2.1,r.2.2),true))]

def arms : Menus :=
  (List.range 6).map fun i => (((1,middle (i+2)),false),
    ((middle ((i+1)%6+2),(i+1)%6+2),false))

def menus (flip : Bool) : Menus :=
  lines.zipIdx.flatMap (fun p => lineMenus flip p.1 p.2) ++ arms

def coordinates : List Edge :=
  lines.flatMap fun r => [(r.1,r.2.1),(r.1,r.2.2),(r.2.1,r.2.2)]

def zero : Bits := List.replicate 21 false

def target (flip : Bool) : Bits := (!flip) :: List.replicate 20 true

def unit (i : Nat) : Bits := (List.range 21).map fun j => j == i

def direction (v : Nat) : Bits := coordinates.map fun e => (e.1 == v) ^^ (e.2 == v)

def pathRows (i : Nat) : Blocks :=
  [[zero,unit (3*i),unit (3*i+1)],[zero,unit (3*i+1),unit (3*i+2)]]

def ordinary : Blocks := (List.range 7).flatMap pathRows

def exceptional : Blocks := (List.range 6).map fun i =>
  [zero,direction (i+2),direction ((i+1)%6+2)]

def expected (flip : Bool) : Mixed :=
  (target flip,(ordinary ++ exceptional).map (fun row => (row,[zero])),[])

theorem menus_simple (flip : Bool) : PairBatch.Simple.simpleCheck (allEdges (menus flip)) = true := by
  cases flip <;> decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.FanoMenus
