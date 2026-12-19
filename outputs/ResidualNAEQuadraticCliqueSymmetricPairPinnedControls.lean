import ResidualNAEQuadraticCliqueSymmetricPairPinnedEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned

set_option maxRecDepth 28000
set_option maxHeartbeats 8500000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster : List Key := (List.range 6).map twin
private def root : Key := twin 0

private def standard (p : Key) : Int :=
  if p.2 < 3 then 8 else if 3 ≤ p.1 then 16 else 24

private def spokes (last : Int) (p : Key) : Int :=
  if p == (0,1) then 7 else if p == (0,3) then 22 else
  if p == (0,4) then 23 else if p == (0,5) then last else standard p

private def separate (p : Key) : Int :=
  if p == (0,3) then 22 else if p == (1,4) then 23 else
  if p == (2,5) then 25 else standard p

private def weighted (f : Key → Int) : List Coupling :=
  roster.map (uniformRow (-24)) ++ (pairs (List.range 6)).flatMap fun p =>
    [uniformRow (f p) ((twin p.1).1,(twin p.2).1),
      uniformRow (f p) ((twin p.1).2,(twin p.2).2)]

private def rows (last : Int) : List Coupling := weighted (spokes last)

theorem spokes_need_pin :
    fits (rows 26) roster (discover (rows 26) roster) = false ∧
    TernaryProfile.minimumValue (TernaryProfile.input (rows 26) roster) = none := by decide

theorem chart_dimensions :
    let m := discover (rows 26) (roster.erase root)
    (chart (fields (rows 26) root m.1.1) (leftRate m)).length = 5 ∧
      (chart (fields (rows 26) root m.1.2) (rightRate m)).length = 7 := by decide

theorem spoke_minimum_zero :
    pivotSearch (rows 26) roster 0 = some true ∧ pivotSearch (rows 26) roster (-1) = some false := by decide

theorem spoke_minimum_negative_two :
    pivotSearch (rows 27) roster (-2) = some true ∧ pivotSearch (rows 27) roster (-3) = some false := by decide

theorem zero_pin_misses_negative :
    let es := rows 27
    let m := discover es (roster.erase root)
    netReaches m (-1) = false ∧ pinnedReaches es root m (-1-penalty es root) = true := by decide

private def witness (i : Nat) : Bool := [0,2,4,7,9,11].contains i

theorem spoke_witness : defectEnergy (rows 27) roster witness = -2 := by decide

theorem separate_pins_unresolved : pivotSearch (weighted separate) roster (-1) = none := by decide

private def inspect (w : Int) : Bool × Option Key × Option Bool :=
  let e := rows w
  (combinedNet e roster, roster.find? (fun p => (pivotTest e roster (-1) p).isSome),
    pivotSearch e roster (-1))

private def solveControl (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeWithPin (t,rows 26)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 6 q))

#eval (inspect 26,inspect 27,(rows 26).length,solveControl (-432),solveControl (-433))

#print axioms spokes_need_pin
#print axioms chart_dimensions
#print axioms spoke_minimum_zero
#print axioms spoke_minimum_negative_two
#print axioms zero_pin_misses_negative
#print axioms spoke_witness
#print axioms separate_pins_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.Pinned
