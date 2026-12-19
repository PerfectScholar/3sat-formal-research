import ResidualNAEQuadraticCliqueSymmetricPairTernaryBridge

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile

set_option maxRecDepth 23000
set_option maxHeartbeats 8500000

private def twin (i : Nat) : Key := (2*i,2*i+1)

private def roster : List Key := (List.range 5).map twin

private def cycle : List Key := [(0,1),(1,2),(2,3),(3,4),(0,4)]

private def rows (w : Int) : List Coupling :=
  roster.map (uniformRow w) ++ cycle.flatMap (fun pq =>
    [uniformRow 4 ((twin pq.1).1,(twin pq.2).1),
      uniformRow 4 ((twin pq.1).2,(twin pq.2).2)])

theorem pentagon_minimum : minimumValue (input (rows (-3)) roster) = some 0 := by decide

theorem weakened_pentagon_minimum : minimumValue (input (rows (-2)) roster) = some (-8) := by decide

private def witness (v : Nat) : Bool := [0,3,4,7].contains v

theorem weakened_pentagon_witness : defectEnergy (rows (-2)) roster witness = -8 := by decide

private def fourClique : State :=
  (0,(pairs [0,1,2,3]).map (fun edge => (edge,(0,0,0,8,-8))))

theorem four_clique_unresolved : minimumValue fourClique = none := by decide

private def observe (w : Int) : Bool × Nat × Option Int × Bool :=
  let s := input (rows w) roster
  (RootDebit.Peel.iteratedCheck (rows w) roster,s.2.length,minimumValue s,profileCheck (rows w) roster)

private def solveControl (t : Int) : Option (Int × Nat × Option Bool) :=
  (recognizeWithProfiles (t,rows (-3))).map (fun q =>
    (q.1,q.2.length,Iteration.terminalWithin 5 q))

#eval (observe (-3),solveControl (-39),solveControl (-40),observe (-2),defectEnergy (rows (-2)) roster witness)

#print axioms pentagon_minimum
#print axioms weakened_pentagon_minimum
#print axioms weakened_pentagon_witness
#print axioms four_clique_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.TernaryProfile
