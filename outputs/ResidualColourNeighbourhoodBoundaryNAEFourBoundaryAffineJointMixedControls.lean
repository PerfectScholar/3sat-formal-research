import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointMixedDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 21000
set_option maxHeartbeats 21000000

private def ports : Pins := (0,1,2,3)

private def armA : Formula :=
  [[(0,true),(1,false),(4,true)],
   [(2,true),(3,true),(5,false)],
   [(6,false),(7,false),(8,false)],
   [(0,true),(2,false),(6,false)],
   [(1,true),(3,false),(7,true)],
   [(4,false),(5,false),(8,true)],
   [(0,true),(3,false),(8,false)],
   [(1,true),(5,false),(6,true)],
   [(4,true),(2,false),(7,false)],
   [(0,false),(5,true),(7,false)],
   [(1,true),(2,true),(8,true)],
   [(4,true),(3,true),(6,true)]]

private def armB : Formula :=
  [[(0,true),(1,false),(9,true)],
   [(2,true),(3,true),(10,false)],
   [(11,false),(12,false),(13,false)],
   [(0,true),(2,false),(11,false)],
   [(1,true),(3,false),(12,true)],
   [(9,false),(10,false),(13,true)],
   [(0,true),(3,false),(13,false)],
   [(1,true),(10,false),(11,true)],
   [(9,true),(2,false),(12,false)],
   [(0,false),(10,true),(12,false)],
   [(1,true),(2,true),(13,true)],
   [(9,true),(3,true),(11,true)]]

private def locks (bit : Bool) : XORSAT.System :=
  [⟨[0,1],false⟩,⟨[0,2],false⟩,⟨[0,3],bit⟩]

private def sample (bit : Bool) : Board := (locks bit,armA ++ armB)

theorem mixed_arms_sat : BoardSat (sample false) := by
  let witness (x : Nat) := [4,7,8,9,12,13].contains x
  refine ⟨witness,?_,rfl⟩
  intro e listed
  change e ∈ locks false at listed
  simp [locks] at listed
  rcases listed with same | same | same <;> subst e <;> rfl

private theorem pins_xor {a : Nat → Bool} {x y : Nat} {bit : Bool}
    (holds : (⟨[x,y],bit⟩ : AffineEquation Nat).Holds a) : a x ^^ a y = bit := by
  cases hx : a x <;> cases hy : a y <;> cases bit <;>
    simp_all [AffineEquation.Holds,Bool.add_eq_xor]

theorem mixed_arms_unsat : ¬ BoardSat (sample true) := by
  rintro ⟨a,given,good⟩
  have h1 : a 0 ^^ a 1 = false := pins_xor (given _ (by change _ ∈ locks true; simp [locks]))
  have h2 : a 0 ^^ a 2 = false := pins_xor (given _ (by change _ ∈ locks true; simp [locks]))
  have h3 : a 0 ^^ a 3 = true := pins_xor (given _ (by change _ ∈ locks true; simp [locks]))
  change (armA ++ armB).evalNAE a = true at good
  have r6 := (models_iff ..).mp good [(0,true),(3,false),(8,false)]
    (List.mem_append_left _ (by simp [armA]))
  have r10 := (models_iff ..).mp good [(1,true),(2,true),(8,true)]
    (List.mem_append_left _ (by simp [armA]))
  cases v0 : a 0 <;> cases v1 : a 1 <;> cases v2 : a 2 <;> cases v3 : a 3 <;> cases v8 : a 8 <;>
    simp_all [Mix,Clause.eval_cons,Literal.eval]

def oneHole : List Phase := phases.filter (fun b => b != zeroForm)

theorem one_hole_rejected : encode ports oneHole = none := by decide +kernel

theorem one_hole_unrepresentable :
    ¬ ∃ (specs : List Spec) (f : Formula), (∀ r ∈ f, r.length ≤ 3) ∧
      (∀ a : Nat → Bool, Holds (render ports specs,f) a ↔ phase ports a ∈ oneHole) := by
  intro possible
  obtain ⟨s,found⟩ := (encode_iff_representable (p := ports) (by decide) oneHole).mpr possible
  rw [one_hole_rejected] at found
  contradiction

private def observe (s : Board) : Option (Nat × Nat × Option Bool) :=
  (step s).map (fun t => (t.1.length,t.2.length,smallVerdict t))

#eval show IO Unit from do
  let s := sample false
  let t := sample true
  let j := (Joint.normalize s,ports)
  let arms := Joint.prepare j (selected (Joint.qry j))
  let low := Joint.table ports arms false
  let high := Joint.table ports arms true
  let mask : List Phase := [(false,false,false),(false,true,false),(true,false,true)]
  unless low == mask && high == mask && (decode low).isNone do
    throw (IO.userError (reprStr (low,high,decode low)))
  let old := (Joint.solveBoard s,Joint.solveBoard t)
  unless old == (none,none) do throw (IO.userError (reprStr old))
  let result := (observe s,observe t,solveBoard s,solveBoard t)
  unless result == (some (3,4,some true),some (3,4,some false),some true,some false) do
    throw (IO.userError (reprStr result))
  IO.println s!"shared boundary on labels {reprStr (pinNames ports)} has relative phases {reprStr low}"
  IO.println s!"prior decisions {reprStr old}"
  IO.println s!"mixed automatic cuts and decisions {reprStr result}"

#print axioms mixed_arms_sat
#print axioms mixed_arms_unsat
#print axioms one_hole_unrepresentable

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint.Mixed
