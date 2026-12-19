import ResidualNAEQuadraticCliqueSymmetricPairJointEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint

set_option maxRecDepth 26000
set_option maxHeartbeats 8400000

private def twin (i : Nat) : Key := (2*i,2*i+1)
private def roster : List Key := (List.range 6).map twin
private def pins : List Key := [twin 0,twin 1,twin 2]

private def baseline (p : Key) : Int :=
  if p.2 < 3 then 8 else if 3 ≤ p.1 then 16 else 24

private def distinctLinks (w : Int) (p : Key) : Int :=
  if p == (0,3) then 22 else if p == (1,4) then 23 else
  if p == (2,5) then w else baseline p

private def rows (w : Int) : List Coupling :=
  roster.map (uniformRow (-24)) ++ (pairs (List.range 6)).flatMap fun p =>
    [uniformRow (distinctLinks w p) ((twin p.1).1,(twin p.2).1),
      uniformRow (distinctLinks w p) ((twin p.1).2,(twin p.2).2)]

theorem separate_repair_gate :
    Pinned.pivotSearch (rows 25) roster (-1) = none ∧
      search 2 (rows 25) roster (-1) = none ∧ select 3 (rows 25) roster = some pins := by decide

theorem separate_exact_zero :
    search 3 (rows 27) roster 0 = some true ∧ search 3 (rows 27) roster (-1) = some false := by decide

theorem separate_exact_negative_two :
    search 3 (rows 28) roster (-2) = some true ∧ search 3 (rows 28) roster (-3) = some false := by decide

theorem joint_difference_needed :
    let es := rows 28
    let xs := remain roster pins
    let m := model es xs
    conditioned es pins xs m [0,0,0] (-1) = false ∧
      conditioned es pins xs m [1,1,1] (-1) = true := by decide

private def witness (i : Nat) : Bool := [0,2,4,7,9,11].contains i

theorem separate_negative_witness : defectEnergy (rows 28) roster witness = -2 := by decide

theorem crossed_override :
    let r := twin 0
    let q := twin 3
    let es := [uniformRow 8 (r.1,q.1),uniformRow 5 (r.1,q.2)]
    bias (setFields es r [(q,-7)]) r q = -7 := by decide

private def solveControl (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeWithJoint 3 (t,rows 27)).map (fun q => (q.1,q.2.length,Iteration.terminalWithin 6 q))

#eval (select 3 (rows 27) roster,(representatives 3).length, Pinned.combinedPin (rows 27) roster,
  search 3 (rows 27) roster (-1),search 3 (rows 28) roster (-1),
  (rows 27).length,solveControl (-432),solveControl (-433))

#print axioms separate_repair_gate
#print axioms separate_exact_zero
#print axioms separate_exact_negative_two
#print axioms joint_difference_needed
#print axioms separate_negative_witness
#print axioms crossed_override

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.ClassCounts.ExceptionSet.Joint
