import ResidualColourPairRigidSelectorParityFeedback
import ResidualColourPairRigidSelectorParityBoardProjectionControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Iterative.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

namespace Worker
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Feedback
  (step select close close_stalled)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection
  (interface)
export CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair
  (expose)
end Worker

private def ordinary (bit : Bool) : CNF Nat :=
  [[(0,true),(1,true)],[(0,false),(1,false)],[(2,true),(3,true)],[(4,bit)]]

private def wires : XORSAT.System :=
  [⟨[0,2],false⟩,⟨[1,3],false⟩,⟨[2,3,4],false⟩]

private def cascade (bit : Bool) : Mixed := (wires,ordinary bit)

private def stalled : Mixed :=
  ([⟨[0,2],false⟩,⟨[1,3],false⟩,⟨[2,3,4,5],false⟩],ordinary true)

private def assignment (v : Nat) : Bool := v == 1 || v == 3 || v == 4

private theorem xor_zero (a b : Bool) : a + b = false ↔ a = b := by cases a <;> cases b <;> decide

private theorem linked {a : Nat → Bool} {u v : Nat}
    (h : (AffineEquation.mk [u,v] false).Holds a) : a u = a v := by
  change a u + (a v + 0) = false at h
  rw [add_zero] at h
  exact (xor_zero _ _).mp h

theorem cascade_sat : Satisfiable (cascade true) := by
  refine ⟨assignment,?_,by decide⟩
  intro e used
  simp only [cascade,wires,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

theorem cascade_unsat : ¬ Satisfiable (cascade false) := by
  rintro ⟨a,base,model⟩
  have left := linked (base ⟨[0,2],false⟩ (by simp [cascade,wires]))
  have right := linked (base ⟨[1,3],false⟩ (by simp [cascade,wires]))
  have holds := (CNF.eval_eq_true_iff ..).mp model
  have pin := holds [(4,false)] (by simp [cascade,ordinary])
  have low : a 4 = false := by simpa [Literal.eval,Clause.eval_cons,Clause.eval_nil] using pin
  have eq := base ⟨[2,3,4],false⟩ (by simp [cascade,wires])
  change a 2 + (a 3 + (a 4 + 0)) = false at eq
  rw [low,← Bool.zero_eq_false,add_zero,add_zero] at eq
  have same : a 0 = a 1 := left.trans (((xor_zero _ _).mp eq).trans right.symm)
  have pos := holds [(0,true),(1,true)] (by simp [cascade,ordinary])
  have neg := holds [(0,false),(1,false)] (by simp [cascade,ordinary])
  cases q : a 1
  · simp [Literal.eval,Clause.eval_cons,Clause.eval_nil,same,q] at pos
  · simp [Literal.eval,Clause.eval_cons,Clause.eval_nil,same,q] at neg

theorem stalled_sat : Satisfiable stalled := by
  refine ⟨assignment,?_,by decide⟩
  intro e used
  simp only [stalled,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl <;> decide

private def entered (bit : Bool) : Mixed := Worker.expose (cascade bit)

theorem pin_first (bit : Bool) :
    Worker.select (entered bit) = some ([4],[⟨[4],bit⟩]) := by cases bit <;> decide +kernel

theorem pin_unlocks_two_regions (bit : Bool) :
    (Worker.interface (entered bit).1 [0,1]).length = 2 ∧
      (Worker.interface (entered bit).1 [2,3]).length = 2 ∧
      (Worker.interface (Worker.step (entered bit)).1 [0,1]).length = 1 ∧
      (Worker.interface (Worker.step (entered bit)).1 [2,3]).length = 1 := by
  cases bit <;> decide +kernel

theorem hidden_pivot_keeps_rank :
    let finish := Worker.close (Worker.expose stalled)
    Worker.select finish = none ∧ (Worker.interface finish.1 [0,1]).length = 2 ∧ finish.2 ≠ [] := by
  decide +kernel

/-- info: [none, none, some true, some false, none] -/
#guard_msgs in
#eval [BoardProjection.ProjectedPorts.attempt (cascade true),BoardProjection.ProjectedPorts.attempt (cascade false),
  FeedbackPorts.attempt (cascade true),FeedbackPorts.attempt (cascade false),FeedbackPorts.attempt stalled]

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves BoardProjection.Controls.cyclic_entry_regression.1,
    attempt_preserves BoardProjection.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.BoardProjection.Iterative.Controls
