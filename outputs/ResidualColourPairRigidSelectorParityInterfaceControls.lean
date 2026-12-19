import ResidualColourPairRigidSelectorParityInterface
import ResidualColourPairRigidSelectorBatchRepairControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface
  (interface)

private def ring (i : Nat) : CNF Nat :=
  [[(i,false),(i+1,true)],[(i+1,false),(i+2,true)],
   [(i+2,true),(i+3,true)],[(i+3,true),(i,true)]]

private def board (flip : Bool) : XORSAT.System :=
  [⟨[0,1,2,3],false⟩,⟨[4,5,6,7],false⟩,⟨[8,9,10,11],false⟩,
    ⟨[2,6],flip⟩,⟨[0,1,3,10],false⟩]

private def coupled (flip : Bool) : Mixed := (board flip,ring 0 ++ ring 4 ++ ring 8)

private def wider : Mixed := (⟨[0,6],false⟩ :: board false,(coupled false).2)

private theorem forced_charge (i : Nat) (a : Nat → Bool)
    (even : (AffineEquation.mk [i,i+1,i+2,i+3] false).Holds a) (model : (ring i).eval a = true) :
    a (i+2) = true := by
  by_contra off
  have no := Bool.eq_false_iff.mpr off
  have rows := (CNF.eval_eq_true_iff ..).mp model
  have second := rows [(i+1,false),(i+2,true)] (by simp [ring])
  have zero₁ : a (i+1) = false := by simpa [Literal.eval,Clause.eval_cons,Clause.eval_nil,no] using second
  have first := rows [(i,false),(i+1,true)] (by simp [ring])
  have zero₀ : a i = false := by simpa [Literal.eval,Clause.eval_cons,Clause.eval_nil,zero₁] using first
  have third := rows [(i+2,true),(i+3,true)] (by simp [ring])
  have one : a (i+3) = true := by simpa [Literal.eval,Clause.eval_cons,Clause.eval_nil,no] using third
  simp [AffineEquation.Holds,zero₀,zero₁,no,one,← Bool.zero_eq_false] at even

theorem coupled_sat : Satisfiable (coupled false) := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  simp only [coupled,board,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl <;> decide

theorem coupled_unsat : ¬ Satisfiable (coupled true) := by
  rintro ⟨a,eqs,cnf⟩
  have first : (ring 0).eval a = true ∧ (ring 4).eval a = true := by
    have all := cnf
    simp only [coupled,CNF.eval_append,Bool.and_eq_true] at all
    exact all.1
  have x := forced_charge 0 a (eqs ⟨[0,1,2,3],false⟩ (by simp [coupled,board])) first.1
  have y := forced_charge 4 a (eqs ⟨[4,5,6,7],false⟩ (by simp [coupled,board])) first.2
  have bridge := eqs ⟨[2,6],true⟩ (by simp [coupled,board])
  simp [AffineEquation.Holds,x,y] at bridge

theorem wider_sat : Satisfiable wider := by
  refine ⟨fun _ => true,?_,by decide⟩
  intro e used
  simp only [wider,board,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem two_syntactic_forms_share_one_bit :
    (interface (board false) [0,1,2,3]).length = 1 := by decide +kernel

theorem independent_form_raises_rank :
    (interface wider.1 [0,1,2,3]).length = 2 := by decide +kernel

/-- info: (some true, some false, none) -/
#guard_msgs in
#eval (ParityPorts.attempt (coupled false),ParityPorts.attempt (coupled true),ParityPorts.attempt wider)

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves BatchRepair.Controls.cyclic_entry_regression.1,
    attempt_preserves BatchRepair.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.BatchRepair.ParityInterface.Controls
