import ResidualColourNeighbourhoodBoundaryNAEFourBoundaryAffineJointNative

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint

open Cslib.Logic.PL Cslib.Complexity
open TwoTerminal (localRows)

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

private def ports : Pins := (0,1,2,3)

private def frame : Formula :=
  [[(0,true),(1,false)],[(0,true),(2,false)],[(0,true),(3,false)]]

private def raw : Formula := parityGadget ++ frame

private def links : XORSAT.System :=
  (List.range 9).map (fun i => ⟨[20+i,21+i],false⟩)

private def givens (bit : Bool) : XORSAT.System :=
  (⟨[4,20],false⟩ :: links) ++ [⟨[29,5],bit⟩]

private def sample (bit : Bool) : Board := (givens bit,raw)

theorem joint_chain_sat : BoardSat (sample true) := by
  let a (x : Nat) := x == 5
  refine ⟨a,?_,rfl⟩
  intro e used
  simp [sample,givens,links] at used
  rcases used with rfl | ⟨i,range,rfl⟩ | rfl
  · rfl
  · have one : 20+i ≠ 5 := by omega
    have two : 21+i ≠ 5 := by omega
    simp [AffineEquation.Holds,a,one,two,Bool.beq_eq_decide_eq,Bool.zero_eq_false]
  · rfl

private theorem pair_equal {a : Nat → Bool} {x y : Nat}
    (h : (⟨[x,y],false⟩ : AffineEquation Nat).Holds a) : a x = a y := by
  cases hx : a x <;> cases hy : a y <;> simp_all [AffineEquation.Holds,Bool.add_eq_xor]

private theorem chain_equal (a : Nat → Bool) (given : (givens false).Holds a) : a 4 = a 5 := by
  have start : a 4 = a 20 := pair_equal (given _ (by simp [givens]))
  have along (i : Nat) (less : i ≤ 9) : a (20+i) = a 20 := by
    induction i with
    | zero => rfl
    | succ k ih =>
      have row : (⟨[20+k,21+k],false⟩ : AffineEquation Nat) ∈ givens false := by
        have occurs : k ∈ List.range 9 := List.mem_range.mpr (by omega)
        exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem occurs))
      have same := pair_equal (given _ row)
      have next : 20+(k+1) = 21+k := by omega
      rw [next]
      exact same.symm.trans (ih (by omega))
  have last : a 29 = a 5 := pair_equal (given _ (by simp [givens]))
  exact start.trans ((along 9 (by decide)).symm.trans last)

theorem joint_chain_unsat : ¬ BoardSat (sample false) := by
  rintro ⟨a,given,model⟩
  have b (v : Nat) (inFrame : [(0,true),(v,false)] ∈ frame) : a 0 = a v := by
    have mix := (models_iff ..).mp model _ (List.mem_append_right _ inFrame)
    have row := (Affine.binaryRow_exact (r := [(0,true),(v,false)]) (by simp) a).mpr mix
    exact pair_equal row
  have h1 := b 1 (by simp [frame])
  have h2 := b 2 (by simp [frame])
  have h3 := b 3 (by simp [frame])
  have h5 := chain_equal a given
  change raw.evalNAE a = true at model
  cases h0 : a 0 <;> cases h4 : a 4 <;>
    simp [raw,parityGadget,frame,CNF.evalNAE,CNF.eval_cons,Clause.eval_cons,Literal.eval,
      h0,h4,← h1,← h2,← h3,← h5] at model

#guard inspect (sample true,ports) == none
#guard Affine.inspect (normalize (sample true),ports) == none
#guard XORSAT.solve (sample true).1 && XORSAT.solve (sample false).1
#guard (normalize (sample true)).1 == [⟨[4,5],true⟩]
#guard (normalize (sample false)).1 == [⟨[4,5],false⟩]

private def checkFixed (s : Board) : Option (Nat × Nat × Option Bool) :=
  (inspect (normalize s,ports)).map (fun t => (t.1.length,t.2.length,verdict t))

#eval show IO Unit from do
  let observed := (checkFixed (sample true),checkFixed (sample false),
    solveBoard (sample true),solveBoard (sample false))
  unless observed == (some (3,3,some true),some (3,3,some false),some true,some false) do
    throw (IO.userError (reprStr observed))
  IO.println (reprStr observed)

#print axioms joint_chain_sat
#print axioms joint_chain_unsat

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.FourBoundary.Affine.Joint
