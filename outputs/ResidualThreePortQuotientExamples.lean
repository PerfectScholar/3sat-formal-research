import ResidualThreePortPrimalHardness
import ResidualThreePortRelativeExamples

namespace CanonicalResidual.ThreePortQuotient.Examples

open Cslib.Logic.PL
open ThreePortRelative.Examples (opposite)
open SemanticSupport ProjectionWidth
open SignedPropagationSubstitution (signedValue)

private def nae : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(1,false),(2,false)]]

private def wires : CNF Nat := [[(0,false),(3,true)],[(1,false),(4,true)],[(2,false),(5,true)],
  [(0,true),(3,false)],[(1,true),(4,false)],[(2,true),(5,false)]]

private theorem wire_truth (a : Nat → Bool) : wires.eval a = true ↔
    a 0 = a 3 ∧ a 1 = a 4 ∧ a 2 = a 5 := by
  let ordered := CommonQuotient.rows 0 3 false ++ CommonQuotient.rows 1 4 false ++ CommonQuotient.rows 2 5 false
  have same (r : Clause Nat) : r ∈ wires ↔ r ∈ ordered := by
    simp only [wires,ordered,CommonQuotient.rows,Bool.not_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    tauto
  have evalEq : wires.eval a = true ↔ ordered.eval a = true := by
    simp only [CNF.eval_eq_true_iff,same]
  rw [evalEq]
  simp [ordered,CNF.eval_append,Bool.and_eq_true,CommonQuotient.rows_eval,signedValue]

private theorem wire_shape : Implicate.Binary (wires,wires) := by
  have test : wires.all (fun r => decide (r.length ≤ 2)) = true := by decide +kernel
  have h : ∀ r ∈ wires, r.length ≤ 2 := fun r hr => of_decide_eq_true (List.all_eq_true.mp test r hr)
  exact ⟨h,h⟩

private theorem wire_model (a : Nat → Bool) : Unate.model (wires,wires) (fun n => a (n % 3)) :=
  Or.inl ((wire_truth _).mpr ⟨rfl,rfl,rfl⟩)

private theorem wire_class {a : Nat → Bool} {n : Nat} (hn : n < 6) (model : Unate.model (wires,wires) a) :
    a n = a (n % 3) := by
  obtain ⟨x,y,z⟩ := (wire_truth a).mp (model.elim id id)
  interval_cases n <;> simp_all

private theorem key_bit (u v : Nat) (hu : u < 6) (hv : v < 6) (b : Bool) :
    CommonQuotient.key (wires,wires) u v b = ((u % 3 == v % 3) && !b) := by
  cases b
  · apply Bool.eq_iff_iff.mpr
    rw [CommonQuotient.key_exact wire_shape]
    simp only [Bool.not_false,Bool.and_true,beq_iff_eq,signedValue]
    constructor
    · intro always
      by_contra apart
      have impossible := always _ (wire_model (fun n => n == u % 3))
      simp [Ne.symm apart] at impossible
    · intro same a model
      rw [wire_class hu model,wire_class hv model,same]
      rfl
  · simp only [Bool.not_true,Bool.and_false]
    apply Bool.eq_false_iff.mpr
    intro hit
    have impossible := (CommonQuotient.key_exact wire_shape u v true).mp hit _ (wire_model (fun _ => false))
    have falseTrue : false = true := impossible
    exact Bool.noConfusion falseTrue

private theorem prism_normal : SingletonScope.normalize opposite = opposite := by decide +kernel

private theorem prism_background : BinaryQuotient.background opposite = (wires,wires) := by decide +kernel

private theorem wire_names : CommonQuotient.active (wires,wires) = [0,3,1,4,2,5] := by decide +kernel

private theorem choose_wire (u : Nat) (small : u < 6) : CommonQuotient.choose (wires,wires) u = (u % 3,false) := by
  have trace : ((CommonQuotient.active (wires,wires)).find? (CommonQuotient.related (wires,wires) u)) =
      ((CommonQuotient.active (wires,wires)).find? (fun v => u % 3 == v % 3)) := by
    apply List.find?_congr
    intro v hv
    have bound : v < 6 := by
      simp [wire_names] at hv
      omega
    rw [CommonQuotient.related,key_bit u v small bound false,key_bit u v small bound true]
    simp
  have chosen : CommonQuotient.representative (wires,wires) u = u % 3 := by
    rw [CommonQuotient.representative,trace,wire_names]
    interval_cases u <;> decide +kernel
  unfold CommonQuotient.choose
  rw [chosen,key_bit u (u % 3) small (by omega) false]
  simp

private theorem prism_edges : BinaryQuotient.edges opposite = [(3,0,false),(4,1,false),(5,2,false)] := by
  unfold BinaryQuotient.edges
  rw [prism_background]
  simp (disch := decide) [CommonQuotient.plan,wire_names,choose_wire]

theorem opposite_rewrites : quotient (SingletonScope.normalize opposite) = nae := by
  rw [prism_normal,quotient,prism_edges]
  decide +kernel

theorem opposite_recovers : ThreePortRelative.run opposite = none ∧ run opposite = some true := by
  have decided : ThreePortRelative.run nae = some true := by decide +kernel
  refine ⟨ThreePortRelative.Examples.opposite_stalls.2,?_⟩
  simp [run,attempt,opposite_rewrites,decided]

end CanonicalResidual.ThreePortQuotient.Examples
