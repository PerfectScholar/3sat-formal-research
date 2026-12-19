import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedAuxDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 21000
set_option maxHeartbeats 32000000

private def ports : Pins := (0,1,2,3)

private def singleA : Formula :=
  [[(0,false),(1,true),(4,false)],
   [(2,false),(3,true),(5,true)],
   [(6,false),(7,true),(8,true)],
   [(0,false),(2,true),(6,true)],
   [(1,true),(3,false),(7,false)],
   [(4,false),(5,true),(8,true)],
   [(0,false),(3,true),(8,false)],
   [(1,true),(5,false),(6,false)],
   [(4,true),(2,false),(7,false)],
   [(0,true),(5,false),(7,true)],
   [(1,true),(2,true),(8,true)],
   [(4,true),(3,false),(6,true)]]

private def singleB : Formula :=
  [[(0,false),(1,true),(9,false)],
   [(2,false),(3,true),(10,true)],
   [(11,false),(12,true),(13,true)],
   [(0,false),(2,true),(11,true)],
   [(1,true),(3,false),(12,false)],
   [(9,false),(10,true),(13,true)],
   [(0,false),(3,true),(13,false)],
   [(1,true),(10,false),(11,false)],
   [(9,true),(2,false),(12,false)],
   [(0,true),(10,false),(12,true)],
   [(1,true),(2,true),(13,true)],
   [(9,true),(3,false),(11,true)]]

private def tripleA : Formula :=
  [[(0,true),(1,true),(4,false)],
   [(2,true),(3,true),(5,false)],
   [(6,false),(7,true),(8,true)],
   [(0,true),(2,true),(6,true)],
   [(1,false),(3,true),(7,false)],
   [(4,true),(5,false),(8,true)],
   [(0,false),(3,true),(8,false)],
   [(1,true),(5,false),(6,true)],
   [(4,true),(2,true),(7,false)],
   [(0,true),(5,true),(7,false)],
   [(1,true),(2,true),(8,true)],
   [(4,false),(3,true),(6,false)]]

private def tripleB : Formula :=
  [[(0,true),(1,true),(9,false)],
   [(2,true),(3,true),(10,false)],
   [(11,false),(12,true),(13,true)],
   [(0,true),(2,true),(11,true)],
   [(1,false),(3,true),(12,false)],
   [(9,true),(10,false),(13,true)],
   [(0,false),(3,true),(13,false)],
   [(1,true),(10,false),(11,true)],
   [(9,true),(2,true),(12,false)],
   [(0,true),(10,true),(12,false)],
   [(1,true),(2,true),(13,true)],
   [(9,false),(3,true),(11,false)]]

private def lock (bit : Bool) : XORSAT.System :=
  [⟨[0,1],bit⟩,⟨[0,2],bit⟩,⟨[0,3],bit⟩]

private def yesBoard : Board := (lock false,singleA ++ singleB)
private def noBoard : Board := (lock true,tripleA ++ tripleB)

theorem single_hole_sat : BoardSat yesBoard := by
  let a (x : Nat) := [6,7,8,11,12,13].contains x
  refine ⟨a,?_,rfl⟩
  intro e used
  change e ∈ lock false at used
  simp [lock] at used
  rcases used with same | same | same <;> subst e <;> rfl

private theorem pins_xor {a : Nat → Bool} {x y : Nat} {bit : Bool}
    (holds : (⟨[x,y],bit⟩ : AffineEquation Nat).Holds a) : (a x ^^ a y) = bit := by
  cases hx : a x <;> cases hy : a y <;> cases bit <;>
    simp_all [AffineEquation.Holds,Bool.add_eq_xor]

theorem three_hole_unsat : ¬ BoardSat noBoard := by
  rintro ⟨a,given,good⟩
  have h1 : (a 0 ^^ a 1) = true := pins_xor (given _ (by change _ ∈ lock true; simp [lock]))
  have h2 : (a 0 ^^ a 2) = true := pins_xor (given _ (by change _ ∈ lock true; simp [lock]))
  have h3 : (a 0 ^^ a 3) = true := pins_xor (given _ (by change _ ∈ lock true; simp [lock]))
  change (tripleA ++ tripleB).evalNAE a = true at good
  have r6 := (models_iff ..).mp good [(0,false),(3,true),(8,false)]
    (List.mem_append_left _ (by simp [tripleA]))
  have r10 := (models_iff ..).mp good [(1,true),(2,true),(8,true)]
    (List.mem_append_left _ (by simp [tripleA]))
  cases v0 : a 0 <;> cases v1 : a 1 <;> cases v2 : a 2 <;> cases v3 : a 3 <;> cases v8 : a 8 <;>
    simp_all [Mix,Clause.eval_cons,Literal.eval]

private def observe (s : Board) : Option (Nat × Nat × Option Bool) :=
  (step s).map (fun t => (t.1.length,t.2.length,Mixed.boundedVerdict 5 t))

private def inspectCut (s : Board) : IO (List Phase × Option Nat) := do
  let j := (Joint.normalize s,ports)
  let ns := selected (Joint.qry j)
  let arms := Joint.prepare j ns
  let low := Joint.table ports arms false
  let high := Joint.table ports arms true
  unless low == high && (Mixed.encode ports low).isNone do
    throw (IO.userError (reprStr (low,high,Mixed.encode ports low)))
  let reduced := inspect j
  unless reduced.isSome && reduced == step s do
    throw (IO.userError (reprStr (reduced,step s)))
  return (missing low,(privateNames ns).head?)

#eval show IO Unit from do
  let y ← inspectCut yesBoard
  let n ← inspectCut noBoard
  unless y.1.length == 1 && n.1.length == 3 && y.2.isSome && n.2.isSome do
    throw (IO.userError (reprStr (y,n)))
  let prior := (Mixed.solveBoard yesBoard,Mixed.solveBoard noBoard)
  unless prior == (none,none) do throw (IO.userError (reprStr prior))
  let now := (observe yesBoard,observe noBoard,solveBoard yesBoard,solveBoard noBoard)
  unless now == (some (3,2,some true),some (3,6,some false),some true,some false) do
    throw (IO.userError (reprStr now))
  IO.println s!"four terminal labels {reprStr (pinNames ports)}"
  IO.println s!"rejected phases and reused private names {reprStr (y,n)}"
  IO.println s!"prior decisions {reprStr prior}"
  IO.println s!"one-auxiliary automatic cuts and decisions {reprStr now}"

#print axioms single_hole_sat
#print axioms three_hole_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed.Aux
