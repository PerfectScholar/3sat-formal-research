import ResidualColourPairRigidSelectorSaturationNative
import ResidualColourPairRigidSelectorFeedbackControls

/-! Two successive boundary substitutions are needed before the last component is decidable. -/
namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

private def chain (b : Bool) : Mixed :=
  ([⟨[0],true⟩,⟨[1,2,3],true⟩,⟨[4,5,6],true⟩],
    [[(1,true),(3,true)],[(4,true),(5,true)],[(5,true),(6,true)],
     [(0,false),(2,true)],[(1,false),(5,b)],
     [(3,true),(7,true)],[(4,true),(7,true)],[(6,true),(7,true)]])

theorem chain_positive : Satisfiable (chain true) := by
  refine ⟨fun v => ([0,1,2,3,5,7] : List Nat).contains v,?_,?_⟩
  · intro e used
    simp only [chain,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> decide
  · decide

theorem chain_negative : ¬ Satisfiable (chain false) := by
  rintro ⟨a,eqs,clauses⟩
  have p := eqs ⟨[0],true⟩ (by simp [chain])
  have q := eqs ⟨[1,2,3],true⟩ (by simp [chain])
  have r := eqs ⟨[4,5,6],true⟩ (by simp [chain])
  have all := (CNF.eval_eq_true_iff ..).mp clauses
  have c13 := all [(1,true),(3,true)] (by simp [chain])
  have c45 := all [(4,true),(5,true)] (by simp [chain])
  have c56 := all [(5,true),(6,true)] (by simp [chain])
  have c02 := all [(0,false),(2,true)] (by simp [chain])
  have c15 := all [(1,false),(5,false)] (by simp [chain])
  have relay (x y z : Bool) : x + (y + z) = true → y = true →
      (x = true ∨ z = true) → x = true := by cases x <;> cases y <;> cases z <;> decide
  have last (x y z : Bool) : x + (y + z) = true → (x = true ∨ y = true) →
      (y = true ∨ z = true) → y = true := by cases x <;> cases y <;> cases z <;> decide
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at c13 c45 c56 c02 c15
  simp [AffineEquation.Holds] at p q r
  have y1 : a 2 = true := by simpa [p] using c02
  simp [relay _ _ _ q y1 c13,last _ _ _ r c45 c56] at c15

private def waveTest : Bool × Bool × Bool × Bool :=
  let s := chain true
  let p := plan s
  let first := round p []
  let second := round p first
  let one := Feedback.Ground.learned (augment s first)
  let two := Feedback.Ground.learned (augment s second)
  (one.contains (2,true),one.contains (5,true),one.contains (5,false),two.contains (5,true))

/-- info: (true, false, false, true) -/
#guard_msgs in
#eval waveTest

private def terminal (b : Bool) : Mixed := ([⟨[0],true⟩],[[(0,b)]])

/-- info: (some false, some true) -/
#guard_msgs in
#eval (mixed (terminal false),mixed (terminal true))

private def wide : Mixed :=
  ([⟨[0,1,2],true⟩],
    [[(0,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)]])

theorem wide_satisfiable : Satisfiable wide := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  have h : e = ⟨[0,1,2],true⟩ := List.mem_singleton.mp used
  subst e
  decide

/-- info: ([], none) -/
#guard_msgs in
#eval (close (plan wide),mixed wide)

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Feedback.Controls.cyclic_entry_regression.1,
    attempt_preserves Feedback.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.Controls
