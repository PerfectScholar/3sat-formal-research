import ResidualColourNeighbourhoodBoundaryNAEFiveBoundaryJointDecision

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary

open Cslib.Logic.PL Cslib.Complexity
open FourBoundary (privateNames)
open FourBoundary.Affine (Board BoardSat)

set_option maxRecDepth 22000
set_option maxHeartbeats 42000000

private def ports : Names := [0,1,2,3,4]
private def hole : Phase := (true,true,true,true)

private def supportRows (u v z w : Nat) : Formula :=
  (ports ++ [u,v]).map (fun x => [(x,true),(z,true),(w,false)])

private def arm (u v z w : Nat) : Formula := supportRows u v z w ++ emit ports u v hole

private def raw : Formula := arm 5 6 7 8 ++ arm 9 10 11 12

private def locks (bit : Bool) : XORSAT.System :=
  ([1,2,3,4] : List Nat).map (fun x => ⟨[0,x],bit⟩) ++ [⟨[7,8],false⟩,⟨[11,12],false⟩]

private def sample (bit : Bool) : Board := (locks bit,raw)

theorem paired_arms_sat : BoardSat (sample false) := by
  let a : Nat → Bool := fun _ => false
  refine ⟨a,?_,rfl⟩
  intro e listed
  change e ∈ locks false at listed
  simp [locks] at listed
  rcases listed with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem pair_xor {a : Nat → Bool} {x y : Nat} {bit : Bool}
    (valid : (⟨[x,y],bit⟩ : AffineEquation Nat).Holds a) : (a y ^^ a x) = bit := by
  cases hx : a x <;> cases hy : a y <;> cases bit <;>
    simp_all [AffineEquation.Holds,Bool.add_eq_xor]

theorem paired_arms_unsat : ¬ BoardSat (sample true) := by
  rintro ⟨a,eqs,good⟩
  have locked (i : Nat) (seen : i ∈ ([1,2,3,4] : List Nat)) : (a i ^^ a 0) = true := by
    apply pair_xor
    apply eqs
    change (⟨[0,i],true⟩ : AffineEquation Nat) ∈ locks true
    exact List.mem_append_left _ (List.mem_map_of_mem seen)
  have forbidden : phase ports a = hole := by
    change (a 1 ^^ a 0,a 2 ^^ a 0,a 3 ^^ a 0,a 4 ^^ a 0) = hole
    rw [locked 1 (by simp),locked 2 (by simp),locked 3 (by simp),locked 4 (by simp)]
    rfl
  have valid : (emit ports 5 6 hole).evalNAE a = true := by
    apply (FiveBoundary.models_iff ..).mpr
    intro r used
    exact (FiveBoundary.models_iff ..).mp good r
      (List.mem_append_left _ (List.mem_append_right _ used))
  exact ((emit_exact (by decide) (by decide) (by decide) (by decide) _ a).mpr
    ⟨a,fun _ _ => rfl,valid⟩) forbidden

private def observe (s : Board) : IO (Option (Names × List Nat × Names × Nat × Nat × Option Bool)) := do
  let source := FourBoundary.Affine.Joint.normalize s
  let chosen := (quintuples source.2).findSome? fun ports => (inspect (source,ports)).map (fun t => (ports,t))
  let some (p,t) := chosen | return none
  let ns := selected (source,p)
  let xs := privateNames ns
  let arms := prepare source ns
  let low := table p arms false
  let high := table p arms true
  unless low == high && missing low == [hole] do
    throw (IO.userError (reprStr (p,low,high)))
  let some (reused,code) := compile (p,xs,low) | throw (IO.userError "Compiler declined the observed profile")
  unless code.length == 3 do throw (IO.userError (reprStr code))
  return some (p,ns.map List.length,reused,t.1.length,t.2.length,
    FourBoundary.Affine.Joint.Mixed.boundedVerdict 7 t)

#eval show IO Unit from do
  let y := sample false
  let n := sample true
  let prior := (FourBoundary.Affine.Joint.Mixed.Aux.solveBoard y,FourBoundary.Affine.Joint.Mixed.Aux.solveBoard n)
  unless prior == (none,none) do throw (IO.userError (reprStr prior))
  let positive ← observe y
  let negative ← observe n
  let some (p,groups,reused,nEq,nRaw,answer) := positive | throw (IO.userError "SAT case had no five-terminal cut")
  let some (q,groups',reused',nEq',nRaw',answer') := negative | throw (IO.userError "UNSAT case had no five-terminal cut")
  unless p == ports && q == ports && groups == [4,4] && groups' == [4,4] &&
      reused.length == 2 && reused'.length == 2 && nEq == 4 && nEq' == 4 && nRaw == 3 && nRaw' == 3 &&
      answer == some true && answer' == some false do
    throw (IO.userError (reprStr (positive,negative)))
  let results := (solveBoard y,solveBoard n)
  unless results == (some true,some false) do throw (IO.userError (reprStr results))
  IO.println s!"four-terminal decisions {reprStr prior}"
  IO.println s!"five-terminal cuts {reprStr (positive,negative)}"
  IO.println s!"automatic decisions {reprStr results}"

#print axioms paired_arms_sat
#print axioms paired_arms_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FiveBoundary
