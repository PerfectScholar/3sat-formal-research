import ResidualColourPairRigidSelectorBinaryInterface
import ResidualColourPairRigidSelectorSharedScaffoldControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
open CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso (boundary)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private def wire (u v : Nat) (flip : Bool) : CNF Nat :=
  [[(u,false),(v,!flip)],[(u,true),(v,flip)]]

private def rows : XORSAT.System :=
  [⟨[0,1],false⟩,Ownership.marker 0 2,Ownership.marker 0 3,
   ⟨[4,5],false⟩,Ownership.marker 4 6,Ownership.marker 4 7]

private def relay (flip : Bool) : Mixed :=
  (rows,wire 0 4 false ++ wire 1 5 flip ++
    ([0,1,2,3,4,5,6,7] : List Nat).map fun v => [(v,true),(8,true)])

private theorem wire_exact (a : Nat → Bool) (u v : Nat) (flip : Bool) :
    (wire u v flip).eval a = true ↔ a u = (a v ^^ flip) := by
  cases au : a u <;> cases av : a v <;> cases flip <;>
    simp [wire,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval,au,av]

theorem relay_sat : Satisfiable (relay false) := by
  refine ⟨fun _ => true,?_ ,?_⟩
  · intro r used
    simp only [relay,rows,List.mem_cons,List.mem_nil_iff,or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact Ownership.marker_tautology .. | decide
  · simp [relay,wire,CNF.eval_cons,CNF.eval_nil,Clause.eval_cons,Clause.eval_nil,Literal.eval]

theorem relay_unsat : ¬ Satisfiable (relay true) := by
  rintro ⟨a,affine,cnf⟩
  have e01 := affine ⟨[0,1],false⟩ (by simp [relay,rows])
  have e45 := affine ⟨[4,5],false⟩ (by simp [relay,rows])
  have pair : (wire 0 4 false).eval a = true ∧ (wire 1 5 true).eval a = true := by
    have all := cnf
    simp only [relay,CNF.eval_append,Bool.and_eq_true] at all
    exact all.1
  have e04 := (wire_exact a 0 4 false).mp pair.1
  have e15 := (wire_exact a 1 5 true).mp pair.2
  have same (x y : Bool) : x + y = false → x = y := by cases x <;> cases y <;> decide
  have h01 := same (a 0) (a 1) (by simpa [AffineEquation.Holds] using e01)
  have h45 := same (a 4) (a 5) (by simpa [AffineEquation.Holds] using e45)
  have h04 : a 0 = a 4 := by simpa using e04
  have impossible := h45.symm.trans (h04.symm.trans (h01.trans e15))
  cases h : a 5 <;> simp [h] at impossible

private def phaseCounts (flip : Bool) : List (Option Nat) :=
  let out := LocalRank.layout (relay flip)
  let table := LocalRank.SharedScaffold.Table.build out.2
  out.1.map fun b =>
    (ProjectedPins.Shared.run (table,17) (boundary out.2.distinctVars b)).map List.length

/-- info: ([some 16, some 16], [some 16, some 16]) -/
#guard_msgs in
#eval (phaseCounts false,phaseCounts true)

/-- info: (none, none, some true, some false) -/
#guard_msgs in
#eval (LocalRank.SharedScaffold.attempt 1 4 (relay false),LocalRank.SharedScaffold.attempt 1 4 (relay true),
  Direct.attempt 1 4 (relay false),Direct.attempt 1 4 (relay true))

private def parity : Mixed :=
  ([⟨[0,1,2],true⟩], [[(0,true),(4,true)],[(1,true),(5,true)],[(2,true),(6,true)]])

theorem parity_sat : Satisfiable parity := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  have h : e = ⟨[0,1,2],true⟩ := List.mem_singleton.mp used
  subst e
  decide

/-- info: none -/
#guard_msgs in
#eval Direct.attempt 1 4 parity

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves SharedScaffold.Controls.cyclic_entry_regression.1,
    attempt_preserves SharedScaffold.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.Controls
