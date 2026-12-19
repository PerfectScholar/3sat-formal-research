import ResidualQuarticUnitSimulationEntry
import ResidualQuarticBinaryReturnControls

/-! The original Fano instance and a strict separation at the final binary test. -/
namespace CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)
open CanonicalResidual.ProjectionWidth
open CanonicalResidual.ProjectionWidth.RelativeBorder

set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

theorem fano_retained : unitSolve fano = some false :=
  unitSolve_extends LiteralSelector.NAEGuardQuotient.Closure.Resolution.Controls.fano_width
    BinaryReturn.Controls.fano_entry_refutes

private def relay (a b : Lit) (p q u v : Nat) : CNF Nat :=
  [[a,b,(p,true)],[(p,false),a,(q,true)],
   [(q,false),(u,true),(v,true)],[(q,false),(u,true),(v,false)],
   [(q,false),(u,false),(v,true)],[(q,false),(u,false),(v,false)]]

def fixture : CNF Nat :=
  relay (1,true) (2,true) 3 4 8 10 ++ relay (1,true) (2,false) 5 6 7 5 ++
  relay (1,false) (2,true) 7 8 4 6 ++ relay (1,false) (2,false) 9 10 4 8

theorem fixture_width : ∀ r ∈ fixture,r.length ≤ 3 := by
  have h : fixture.all (fun r => decide (r.length ≤ 3)) = true := by decide +kernel
  exact fun r hr => of_decide_eq_true (List.all_eq_true.mp h r hr)

private def witnessNames (x y : Nat) : List Nat :=
  match x with
  | 1 => if [3,4,8,10].contains y then [2,5,6] else [3,4]
  | 2 => if y == 3 then [1,7,8] else if y == 4 then [1,7] else if y == 7 then [3,4] else [3]
  | 3 => if y == 7 then [2] else [1]
  | _ => []

private def modelAt (e : Pair) (v : Nat) : Bool := (witnessNames e.1.1 e.2.1).contains v

private theorem old_cut_models : ∀ e ∈ candidates fixture, e.1.2 = true → e.2.2 = true →
    (board (buffer fixture) e).eval (modelAt e) = true := by
  let data := buffer fixture
  have verified : (candidates fixture).all (fun e =>
    !(e.1.2 && e.2.2) || (board data e).eval (modelAt e)) = true := by decide +kernel
  intro e he l r
  have useful := List.all_eq_true.mp verified e he
  simpa only [l,r,Bool.and_self,Bool.not_true,Bool.false_or,data] using useful

private def allFalse (_ : Nat) : Bool := false

private theorem no_original_binary : HornHull.binaryPart fixture = [] := by decide +kernel

attribute [local irreducible] rejects board buffer learned in
theorem old_frame_sat : (frame fixture).Satisfiable := by
  refine ⟨allFalse,(CNF.eval_eq_true_iff ..).mpr ?_⟩
  intro r hr
  rw [frame,no_original_binary,List.nil_append] at hr
  rw [learned] at hr
  obtain ⟨e,kept,rfl⟩ := List.mem_map.mp hr
  obtain ⟨available,accepted⟩ := List.mem_filter.mp kept
  by_cases l : e.1.2 = false
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨e.1,by simp,l.symm⟩
  by_cases r : e.2.2 = false
  · exact (Clause.eval_eq_true_iff ..).mpr ⟨e.2,by simp,r.symm⟩
  exact ((rejects_iff _ _).mp accepted
    ⟨modelAt e,old_cut_models e available (Bool.eq_true_of_not_eq_false l) (Bool.eq_true_of_not_eq_false r)⟩).elim

private def frontCuts : List Pair :=
  [((1,true),(2,true)),((1,true),(2,false)),((1,false),(2,true)),((1,false),(2,false))]

private def frontRows : CNF Nat := frontCuts.map fun e => [e.1,e.2]

private theorem front_in_learned : frontRows ⊆ unitLearned fixture := by
  have verified : frontCuts.all (fun e => (candidates fixture).contains e && unitRejects fixture e) = true := by
    decide +kernel
  intro r hr
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
  obtain ⟨candidate,accepted⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified e he)
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.contains_iff_mem.mp candidate,accepted⟩)

private theorem front_unsat : ¬ frontRows.Satisfiable := by
  rintro ⟨a,model⟩
  let r : Clause Nat := [(1,!a 1),(2,!a 2)]
  have used : r ∈ frontRows := by
    cases h : a 1 <;> cases h' : a 2 <;> simp [r,frontRows,frontCuts,h,h']
  have no : r.eval a = false := by
    cases h : a 1 <;> cases h' : a 2 <;> simp [r,Clause.eval_cons,Literal.eval,h,h']
  exact Bool.false_ne_true (no.symm.trans ((CNF.eval_eq_true_iff ..).mp model r used))

private theorem front_in_frame {r : Clause Nat} (hr : r ∈ frontRows) : r ∈ unitFrame fixture := by
  rw [unitFrame]
  exact List.mem_append_right _ (front_in_learned hr)

attribute [local irreducible] unitReject unitFrame frontRows in
theorem new_frame_unsat : ¬ (unitFrame fixture).Satisfiable := by
  rintro ⟨a,model⟩
  exact front_unsat ⟨a,(CNF.eval_eq_true_iff ..).mpr fun r hr =>
    (CNF.eval_eq_true_iff ..).mp model r (front_in_frame hr)⟩

theorem strict_final_rejection : reject fixture = false ∧ unitReject fixture = true :=
  ⟨Bool.eq_false_of_not_eq_true (fun old => (reject_iff _).mp old old_frame_sat),
    (unitReject_iff _).mpr new_frame_unsat⟩

theorem first_trail :
    (fixture.restrictList (denial ((1,true),(2,true)))).unitTrail = [(3,true),(4,true)] := by
  decide +kernel

end CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Controls
