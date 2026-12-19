import ResidualColourPairRigidSelectorFeedbackNative
import ResidualColourPairRigidSelectorOwnershipControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineRows (Equations)
open PhaseJoin.AffineClauseVolume (Satisfiable)

private def source (bit : Bool) : Mixed :=
  ([⟨[0,1,2],true⟩,⟨[3,4,5],true⟩],
    [[(0,true),(1,true)],[(0,true),(2,true)],
     [(3,true),(4,true)],[(4,true),(5,true)],
     [(0,false),(4,bit)],[(3,true),(7,true)],[(5,true),(8,true)]])

namespace Layout
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso
  (boundary)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context
  (finish)
export CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
  (attempt compile)
end Layout

private theorem width (b : Bool) : Binary (source b).2 := by
  intro r used
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact le_rfl

private def reports (b : Bool) := Reports.build 1 4 (source b) (Reports.layout (source b))

theorem old_branch_abstains_of_partial (b : Bool) (rejected : (reports b).all Option.isSome = false) :
    Layout.attempt 1 4 (source b) = none := by
  have live : XORSAT.solve (source b).1 = true := by cases b <;> decide
  have binary : (source b).2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r used => decide_eq_true (width b r used)
  have no : (Reports.build 1 4 (source b) (Reports.layout (source b))).all Option.isSome = false := rejected
  simp [Layout.attempt,Layout.compile,binary,live,Layout.finish,no]

private theorem odd_first (x y z : Bool) :
    x + (y + z) = true → (x = true ∨ y = true) → (x = true ∨ z = true) → x = true := by
  cases x <;> cases y <;> cases z <;> decide

theorem sat_positive : Satisfiable (source true) := by
  refine ⟨fun v => ([0,4,7,8] : List Nat).contains v,?_,?_⟩
  · intro e used
    simp only [source,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> decide
  · decide

theorem unsat_negative : ¬ Satisfiable (source false) := by
  rintro ⟨a,eqs,clauses⟩
  have p := eqs ⟨[0,1,2],true⟩ (by simp [source])
  have q := eqs ⟨[3,4,5],true⟩ (by simp [source])
  have all := (CNF.eval_eq_true_iff ..).mp clauses
  have c01 := all [(0,true),(1,true)] (by simp [source])
  have c02 := all [(0,true),(2,true)] (by simp [source])
  have c34 := all [(3,true),(4,true)] (by simp [source])
  have c45 := all [(4,true),(5,true)] (by simp [source])
  have c04 := all [(0,false),(4,false)] (by simp [source])
  have middle (x y z : Bool) : x + (y + z) = true → (x = true ∨ y = true) →
      (y = true ∨ z = true) → y = true := by cases x <;> cases y <;> cases z <;> decide
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at c01 c02 c34 c45 c04
  simp [AffineEquation.Holds] at p q
  simp [(odd_first _ _ _ p c01 c02),(middle _ _ _ q c34 c45)] at c04

theorem learned_unit_forces_boundary {b : Bool} {a : Nat → Bool}
    (unit : [(0,true)] ∈ learnedRows (source b)) (model : (addRows (source b)).2.eval a = true) :
    a 4 = b := by
  have all := (CNF.eval_eq_true_iff ..).mp model
  have x := all [(0,true)] (List.mem_append_right _ unit)
  have connection := all [(0,false),(4,b)] (List.mem_append_left _ (by simp [source]))
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at x connection
  simpa [x] using connection

private def boundaryCounts (s : Mixed) : List Nat :=
  let chosen := Reports.layout s
  chosen.1.map fun block => (Layout.boundary chosen.2.distinctVars block).length

/-- info: ([false, true], [false, true]) -/
#guard_msgs in
#eval ((reports false).map Option.isSome,(reports true).map Option.isSome)

/-- info: ([], [], true, true) -/
#guard_msgs in
#eval (Ground.learned (source false),Ground.learned (source true),
  (Ground.learned (addRows (source false))).contains (4,false),
  (Ground.learned (addRows (source true))).contains (4,true))

/-- info: ([3, 1], [2, 0]) -/
#guard_msgs in
#eval (boundaryCounts (source true),boundaryCounts (next (source true)))

/-- info: (some false, some true) -/
#guard_msgs in
#eval (mixed (source false),mixed (source true))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves Ownership.Controls.cyclic_entry_regression.1,
    attempt_preserves Ownership.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Controls
