import ResidualColourPairRigidSelectorClauseRepair
import ResidualColourPairRigidSelectorProjectedHullControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel
  (dominates dominates_exact remove repair close close_stable remaining_obstruction select)
open PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome.Parallels (directions)

private def left : Clause Nat := [(0,true),(1,true)]
private def right (sign : Bool) : Clause Nat := [(0,true),(2,sign)]
private def row : AffineEquation Nat := ⟨[0,1,2],false⟩
private def equations : XORSAT.System := [row]
private def paired (sign : Bool) : Mixed := (equations,[left,right sign])

theorem same_rejections (a : Nat → Bool) (model : equations.Holds a) :
    left.eval a = (right true).eval a := by
  have parity := model row (by simp [equations])
  have eq : a 0 + (a 1 + a 2) = false := by simpa [row,AffineEquation.Holds] using parity
  cases x : a 0 <;> cases y : a 1 <;> cases z : a 2 <;>
    simp_all [left,right,Clause.eval_cons,Clause.eval_nil,Literal.eval,← Bool.zero_eq_false]

theorem both_dominate :
    dominates equations left (right true) = true ∧ dominates equations (right true) left = true := by
  rw [dominates_exact,dominates_exact]
  exact ⟨fun a model hit => (same_rejections a model).symm.trans hit,
    fun a model hit => (same_rejections a model).trans hit⟩

theorem no_initial_private_repair :
    repair (directions equations) [left] (right true) = false ∧
      repair (directions equations) [right true] left = false := by decide +kernel

private theorem parity_model {a : Nat → Bool} (valid : row.Holds a) : equations.Holds a := by
  intro r hr
  have eq : r = row := List.mem_singleton.mp hr
  subst r
  exact valid

theorem opposite_witnesses :
    (∃ a, equations.Holds a ∧ left.eval a = false ∧ (right false).eval a = true) ∧
    (∃ a, equations.Holds a ∧ left.eval a = true ∧ (right false).eval a = false) := by
  exact ⟨⟨fun _ => false,parity_model (by decide),by decide,by decide⟩,
    ⟨fun v => v == 1 || v == 2,parity_model (by decide),by decide,by decide⟩⟩

theorem paired_sat (sign : Bool) : Satisfiable (paired sign) := by
  refine ⟨fun v => v == 0 || v == 2,parity_model (by decide),?_⟩
  cases sign <;> decide

private def linked : Mixed :=
  ([⟨[0,1,2],false⟩,⟨[3,4,5],false⟩],
    [[(0,false),(3,true)],[(0,true),(3,false)],
     [(1,false),(4,true)],[(1,true),(4,false)],[(2,true),(5,true)]])

/-- info: (none, none, some true, none) -/
#guard_msgs in
#eval (ProjectedHull.Projected.attempt (paired true),ProjectedHull.Projected.attempt (paired false),
  ClauseRepair.attempt (paired true),ClauseRepair.attempt (paired false))

/-- info: (none, some true) -/
#guard_msgs in
#eval (ProjectedHull.Projected.attempt linked,ClauseRepair.attempt linked)

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves ProjectedHull.Controls.cyclic_entry_regression.1,
    attempt_preserves ProjectedHull.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.Controls
