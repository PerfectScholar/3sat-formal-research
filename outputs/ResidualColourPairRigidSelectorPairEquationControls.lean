import ResidualColourPairRigidSelectorPairEquation
import ResidualColourPairRigidSelectorClauseRepairControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open PhaseJoin.AffineWidthTwo (mix3)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation
  (replace replace_complete checks_exact)

private def left : Clause Nat := [(0,true),(1,true)]
private def right : Clause Nat := [(0,true),(2,false)]

private def board (extra : Bool) : XORSAT.System :=
  [⟨if extra then [0,1,2,3] else [0,1,2],false⟩]

private def paired (extra : Bool) : Mixed := (board extra,[left,right])

private def query (extra : Bool) : XORSAT.System × (Clause Nat × Clause Nat) :=
  (board extra,(left,right))

theorem exact_unit (a : Nat → Bool) (model : (board false).Holds a) :
    a 0 = true ↔ left.eval a = true ∧ right.eval a = true := by
  have row := model ⟨[0,1,2],false⟩ (by simp [board])
  have h : a 0 + (a 1 + a 2) = false := by simpa [AffineEquation.Holds] using row
  cases p : a 0 <;> cases q : a 1 <;> cases r : a 2 <;>
    simp_all [left,right,Literal.eval,Clause.eval_cons,Clause.eval_nil,← Bool.zero_eq_false]

private theorem respect_single {e : AffineEquation Nat} {a : Nat → Bool} (yes : e.Holds a) :
    AffineSystem.Holds [e] a := by simpa [AffineSystem.Holds]

private theorem respects_board {a : Nat → Bool} {extra : Bool}
    (h : (AffineEquation.mk (if extra then [0,1,2,3] else [0,1,2]) false).Holds a) :
    (board extra).Holds a := by simpa [board,AffineSystem.Holds]

theorem no_exact_equation :
    ¬ ∃ e : AffineEquation Nat, ∀ a, (board true).Holds a →
      (e.Holds a ↔ left.eval a = true ∧ right.eval a = true) := by
  rintro ⟨e,presents⟩
  let a (v : Nat) := v == 1 || v == 3
  let b (v : Nat) := v == 0 || v == 3
  let c (v : Nat) := v == 0 || v == 1
  let mix (v : Nat) := a v + b v + c v
  have yes (v : Nat → Bool) (g : (board true).Holds v) (x : left.eval v = true) (y : right.eval v = true) :
      AffineSystem.Holds [e] v := respect_single ((presents v g).mpr ⟨x,y⟩)
  have aa := yes a (respects_board (by decide)) (by decide) (by decide)
  have bb := yes b (respects_board (by decide)) (by decide) (by decide)
  have cc := yes c (respects_board (by decide)) (by decide) (by decide)
  have on : AffineSystem.Holds [e] mix := mix3 aa bb cc
  have fitted : e.Holds mix := on e List.mem_cons_self
  have bad : left.eval mix = false := by decide
  have contradiction := ((presents mix (respects_board (by decide))).mp fitted).1
  rw [bad] at contradiction
  exact Bool.noConfusion contradiction

theorem crossing_declines :
    (replace (query true)).isSome = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  have proof := (replace_complete (q := query true) (by decide) (by decide)).mp yes
  exact no_exact_equation proof

private def ring : Mixed := (board true,
  [[(0,true),(1,true)],[(1,true),(2,true)],[(2,true),(3,true)],[(3,true),(0,true)]])

/-- info: (some ([0], true), none) -/
#guard_msgs in
#eval ((replace (query false)).map fun e => (e.vars,e.rhs),
  (replace (query true)).map fun e => (e.vars,e.rhs))

/-- info: (none, some true, none) -/
#guard_msgs in
#eval (Repair.ClauseRepair.attempt (paired false),
  Fused.attempt (paired false),Fused.attempt ring)

theorem crossing_sat : Satisfiable (paired true) := by
  refine ⟨fun v => v == 0 || v == 1,respects_board (by decide),by decide⟩

theorem ring_sat : Satisfiable ring :=
  ⟨fun _ => true,respects_board (by decide),by decide⟩

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Repair.Controls.cyclic_entry_regression.1,
    attempt_preserves Repair.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.Controls
