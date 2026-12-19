import ResidualColourPairRigidSelectorTwoDirections
import ResidualColourPairRigidSelectorBlockRepairControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.TwoDirections
  (Bits Move pivot ready covers_exact move column signature)

private def specimen : Mixed :=
  ([⟨[0,1,2,3],false⟩],
    [[(0,false),(1,true)],[(1,false),(2,true)],[(2,true),(3,true)],[(3,true),(0,true)]])

private def good : Move := ([0,2],[0,3])

private def bad : Move := ([0,2],[0,1])

theorem different_pivots : pivot good [0,1,2,3] = some (0,2) ∧
    pivot bad [0,1,2,3] = some (0,1) := by decide

theorem one_direction_fails (ns : List Nat) :
    CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.ready
      specimen.1 specimen.2 ns = false :=
  BlockRepair.Controls.doubly_signed_no_single_translation ns

set_option maxHeartbeats 2200000 in
theorem right_pair_passes : ready specimen.1 specimen.2 good = true := by decide +kernel

theorem wrong_orbit_has_no_model (b : Bits) : specimen.2.eval (move bad b (fun _ => false)) = false := by
  rcases b with ⟨x,y⟩
  cases x <;> cases y <;> decide

set_option maxHeartbeats 2200000 in
theorem other_pair_fails : ready specimen.1 specimen.2 bad = false := by decide +kernel

/-- info: (none, some true, some true) -/
#guard_msgs in
#eval (BlockRepair.SharedFlip.direct specimen,TwoFlips.direct specimen,TwoFlips.attempt specimen)

def coordinateUnits (n : Nat) : CNF Nat := (List.range n).map fun v => [(v,true)]

theorem independent_units_require_translations (n : Nat) {T : Type} [Fintype T]
    (delta : T → Nat → Bool)
    (uniform : ∀ a : Nat → Bool, ∃ b : T, (coordinateUnits n).eval (fun v => delta b v + a v) = true) :
    2^n ≤ Fintype.card T := by
  let read (b : T) (v : Fin n) := !(delta b v.val)
  have surject : Function.Surjective read := by
    intro x
    let a (v : Nat) := if h : v < n then x ⟨v,h⟩ else false
    obtain ⟨b,fit⟩ := uniform a
    refine ⟨b,funext (fun v => ?_)⟩
    have listed : v.val ∈ List.range n := List.mem_range.mpr v.isLt
    have row := (CNF.eval_eq_true_iff ..).mp fit [(v.val,true)] (List.mem_map_of_mem listed)
    have bit : delta b v.val + a v.val = true := by
      simpa [Clause.eval_cons,Clause.eval_nil,Literal.eval] using row
    rw [show a v.val = x v from dite_eq_left v.isLt] at bit
    have cancel (u v : Bool) : u + v = true → (!u) = v := by cases u <;> cases v <;> decide
    exact cancel _ _ bit
  simpa [Fintype.card_fun] using Fintype.card_le_of_surjective read surject

theorem three_units_need_more_orientations (p : Move) :
    ¬ ∀ a : Nat → Bool, ∃ b : Bits, (coordinateUnits 3).eval (move p b a) = true := by
  intro uniform
  have bound := independent_units_require_translations 3 (fun (b : Bits) v => column b (signature p v)) uniform
  norm_num [Fintype.card_prod] at bound

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves BlockRepair.Controls.cyclic_entry_regression.1,
    attempt_preserves BlockRepair.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.TwoDirections.Controls
