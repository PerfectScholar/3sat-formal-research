import ResidualNAEQuadraticCliqueSymmetricPairPeelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

private def twin (i : Nat) : Key := (2*i,2*i+1)

private def roster : List Key := (List.range 12).map twin

private def gadget (offset : Nat) : List Coupling :=
  [((offset,offset+1),6),((offset,offset+2),6),((offset+1,offset+2),6),
    ((offset,offset+3),1),((offset+3,offset+4),6),((offset+4,offset+5),6)]

private def logical (w : Int) : List Coupling := gadget 0 ++ gadget 6 ++ [((0,6),w)]

private def rows (w : Int) : List Coupling :=
  roster.map (uniformRow (-4)) ++ (logical w).flatMap
    (fun e => [uniformRow e.2 ((twin e.1.1).1,(twin e.1.2).1),
      uniformRow e.2 ((twin e.1.1).2,(twin e.1.2).2)])

private def witness (v : Nat) : Bool := [0,3,7,8,11,13,14,18,21,22].contains v

theorem first_branch_payment :
    offer (rows 1,roster) (twin 0) [twin 1,twin 2] =
      some (paidState (rows 1,roster) (twin 0) [twin 1,twin 2] 2) := by decide

theorem overspent_bridge : defectEnergy (rows 3) roster witness = -2 := by decide

private def observe (w : Int) : Bool × Nat × Bool :=
  let s := (rows w,roster)
  let final := close s
  (combinedRootCheck s.1 s.2, final.2.length, iteratedCheck s.1 s.2)

private def solveControl (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeAfterPeel (t,rows 1)).map (fun q =>
    (q.1,q.2.length,Iteration.terminalWithin 12 q))

#eval (observe 1,solveControl (-126),solveControl (-127),observe 3,defectEnergy (rows 3) roster witness)

#print axioms first_branch_payment
#print axioms overspent_bridge

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.RootDebit.Peel
