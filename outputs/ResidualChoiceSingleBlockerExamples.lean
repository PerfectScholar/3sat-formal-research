import ResidualChoiceSingleBlockerNative

/-! Same source row widths and variable names, with one sign flipped. -/
namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker

open Cslib.Logic.PL Cslib.Complexity

def control (bit : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,bit)],[(1,false)],[(2,false)]]

private theorem control_truth (b : Bool) : control b ∈ ThreeSAT ↔ b = true := by
  cases b with
  | false =>
    simp only [Bool.false_eq_true,iff_false]
    rintro ⟨_,a,model⟩
    cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
      simp [control,CNF.eval_cons,Clause.eval_cons,Literal.eval,x,y,z] at model
  | true =>
    simp only [iff_true]
    exact ⟨by decide +kernel,fun v => v == 0,by decide +kernel⟩

theorem matched_truth (b : Bool) :
    (project (fromThreeSAT (control b))).Satisfiable ↔ b = true :=
  (output_exact _).trans (control_truth b)

theorem matched_decline (b : Bool) : run (fromThreeSAT (control b)) = none := by
  have narrowNo : narrow (collapsed (prepared (control b))) = false := by
    cases b <;> decide +kernel
  have shapeYes := shape_exact.mpr (fromThreeSAT_fits (control b)).toOriented
  simp only [run,shapeYes,ite_true,project_collapses,narrowNo,Bool.false_eq_true,ite_false]

theorem matched_size (b : Bool) :
    (project (fromThreeSAT (control b))).length = 22 := by
  rw [output_rows]
  cases b <;> decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.SingleBlocker
