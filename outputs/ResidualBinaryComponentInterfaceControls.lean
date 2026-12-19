import ResidualBinaryComponentInterfaceNative
import ResidualBinaryComponentInterfaceObstruction

namespace CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface.Controls

open Cslib.Logic.PL
open TwoNameComponentQuotient (blocks work)

set_option maxHeartbeats 7400000
set_option maxRecDepth 25000

def edges (n : Nat) : CNF Nat :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter fun j => decide (i < j)).map fun j => [(i,true),(j,false)]

def addWitnesses (start : Nat) (f : CNF Nat) : CNF Nat :=
  f.zipIdx.flatMap fun p =>
    [p.1 ++ [(start+p.2,true)],p.1 ++ [(start+p.2,false)]]

theorem add_witnesses_eval (start : Nat) (f : CNF Nat) (a : Nat → Bool) :
    (addWitnesses start f).eval a = f.eval a := by
  apply Bool.eq_iff_iff.mpr
  have row (c : Clause Nat) (v : Nat) :
      Clause.eval a (c ++ [(v,true)]) = true ∧ Clause.eval a (c ++ [(v,false)]) = true ↔ c.eval a = true := by
    cases value : a v <;> simp [Clause.eval,List.any_append,Literal.eval,value]
  constructor
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hc
    have listed : (c,i) ∈ f.zipIdx := by
      apply List.mem_zipIdx_iff_getElem?.mpr
      exact List.getElem?_eq_some_iff.mpr ⟨hi,eq⟩
    apply (row c (start+i)).mp
    have hit := (CNF.eval_eq_true_iff ..).mp yes
    exact ⟨hit _ (List.mem_flatMap.mpr ⟨(c,i),listed,by simp⟩),
      hit _ (List.mem_flatMap.mpr ⟨(c,i),listed,by simp⟩)⟩
  · intro yes
    apply (CNF.eval_eq_true_iff ..).mpr
    intro c hc
    obtain ⟨⟨r,i⟩,inside,one⟩ := List.mem_flatMap.mp hc
    have holds := (CNF.eval_eq_true_iff ..).mp yes r
      (by rw [← List.zipIdx_map_fst 0 f]; exact List.mem_map_of_mem inside)
    have two := (row r (start+i)).mpr holds
    simp only [List.mem_cons,List.not_mem_nil,or_false] at one
    rcases one with rfl | rfl
    · exact two.1
    · exact two.2

def positive : CNF Nat := addWitnesses 4 (edges 4)
def negative : CNF Nat := [[(0,false)],[(1,true)]] ++ positive

def inspect (f : CNF Nat) :=
  (highNames f 3,(locate 14 f).map (fun p => (p.1,work p.2,(compiled 14 p.2).length)),
    solveWith 14 f,TwoNameComponentQuotient.solveWith 14 f)

/-- info: ([0, 1, 2, 3], some ([0, 1, 2, 3], 12, 6), some true, none) -/
#guard_msgs in
#eval inspect positive

/-- info: ([0, 1, 2, 3], some ([0, 1, 2, 3], 14, 8), some false, none) -/
#guard_msgs in
#eval inspect negative

theorem threshold_finds_four : highNames negative 3 = [0,1,2,3] := by decide +kernel
theorem checks_wrapped_model : solveWith 14 positive = some true := by decide +kernel
theorem checks_wrapped_refutation : solveWith 14 negative = some false := by decide +kernel
theorem old_cut_count_declines : TwoNameComponentQuotient.solveWith 14 negative = none := by decide +kernel
theorem old_minimum_work :
    (TwoNameComponentQuotient.locate 130 negative).map TwoNameComponentQuotient.price = some 130 := by
  decide +kernel
theorem no_plan_at_zero : solveWith 0 positive = none := by decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.BinaryComponentInterface.Controls
