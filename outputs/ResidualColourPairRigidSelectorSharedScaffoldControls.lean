import ResidualColourPairRigidSelectorSharedScaffoldNative
import ResidualColourPairRigidSelectorSaturationControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.PinSummary.ExteriorScope

private def frame (joined : Bool) : CNF Nat :=
  [[(0,false),(10,true)],[((if joined then 10 else 11),false),(1,false)]]

theorem transitive_conflict {a : Nat → Bool} (model : (frame true).eval a = true) (left : a 0 = true) :
    a 1 = false := by
  have all := (CNF.eval_eq_true_iff ..).mp model
  have first := all [(0,false),(10,true)] (by simp [frame])
  have second := all [(10,false),(1,false)] (by simp [frame])
  simp [Literal.eval,Clause.eval_cons,Clause.eval_nil,left] at first
  simpa [Literal.eval,Clause.eval_cons,Clause.eval_nil,first] using second

theorem repeated_name :
    ProjectedPins.Shared.run (GuardImplicationTable.build ([] : CNF Nat),2) [2,2] =
      some [[(2,false),(2,false)],[(2,true),(2,true)]] := by
  have width : ProjectedPins.Binary ([] : CNF Nat) := by simp [ProjectedPins.Binary]
  rw [ProjectedPins.Shared.run_eq width]
  decide +kernel

theorem empty_clause :
    ProjectedPins.Shared.run (GuardImplicationTable.build ([[]] : CNF Nat),0) [] = some [] := by
  have width : ProjectedPins.Binary ([[]] : CNF Nat) := by simp [ProjectedPins.Binary]
  rw [ProjectedPins.Shared.run_eq width]
  decide +kernel

private def phases (joined : Bool) : Option Nat :=
  (ProjectedPins.Shared.run (GuardImplicationTable.build (frame joined),3) [0,1]).map List.length

/-- info: (some 3, none) -/
#guard_msgs in
#eval (phases true,phases false)

private def terminal (b : Bool) : Mixed := ([⟨[0],true⟩],[[(0,b)]])

/-- info: (some false, some true) -/
#guard_msgs in
#eval (mixed (terminal false),mixed (terminal true))

private def relay (b : Bool) : Mixed :=
  ([⟨[0],true⟩,⟨[1,2,3],true⟩,⟨[4,5,6],true⟩],
    [[(1,true),(3,true)],[(4,true),(5,true)],[(5,true),(6,true)],
     [(0,false),(2,true)],[(1,false),(5,b)],
     [(3,true),(7,true)],[(4,true),(7,true)],[(6,true),(7,true)]])

/-- info: (some true, some false) -/
#guard_msgs in
#eval (mixed (relay true),mixed (relay false))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false := by
  rw [attempt_eq,attempt_eq]
  exact Saturation.Controls.cyclic_entry_regression

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.Controls
