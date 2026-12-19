import ResidualColourPairRigidSelectorBlockRepair
import ResidualColourPairRigidSelectorPairEquationControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.Controls

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)
open CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair
  (ready inside covers orientation_conflict ready_agree)

local notation "rest" =>
  CanonicalResidual.BinaryFrameMonomials.SharedProjection.JointHull.Peel.PairEquation.BlockRepair.outside

private def parity : XORSAT.System := [⟨[0,1,2,3],false⟩]

private def ring (first second : Bool) : Mixed :=
  (parity,[[(0,!first),(1,true)],[(1,!second),(2,true)],
    [(2,true),(3,true)],[(3,true),(0,true)]])

theorem original_block : ready parity (ring false false).2 [0,1] = true := by decide +kernel

theorem switched_block : ready parity (ring true false).2 [2,3] = true := by decide +kernel

private theorem parity_model {a : Nat → Bool}
    (fits : (AffineEquation.mk [0,1,2,3] false).Holds a) : parity.Holds a := by
  intro e used
  have id : e = ⟨[0,1,2,3],false⟩ := List.mem_singleton.mp used
  subst e
  exact fits

theorem original_block_conflict_after_sign :
    covers parity [0,1] (inside [0,1] (ring true false).2) = false := by
  apply (orientation_conflict ..).mpr
  exact ⟨fun v => v == 0 || v == 2,parity_model (by decide),by decide,by decide⟩

theorem doubly_signed_sat : Satisfiable (ring true true) :=
  ⟨fun _ => true,parity_model (by decide),by decide⟩

private def supportOf (a b c d : Bool) : List Nat :=
  (if a then [0] else []) ++ (if b then [1] else []) ++ (if c then [2] else []) ++ if d then [3] else []

private theorem finite_obstruction (a b c d : Bool) :
    ready parity (ring true true).2 (supportOf a b c d) = false := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem doubly_signed_no_single_translation (ns : List Nat) :
    ready parity (ring true true).2 ns = false := by
  let bounded := ([0,1,2,3] : List Nat).filter ns.contains
  have agree (v : Nat) (name : v ∈ ([0,1,2,3] : List Nat)) : ns.contains v = bounded.contains v := by
    apply Bool.eq_iff_iff.mpr
    simp [bounded,name]
  have affine : XORSAT.labels parity ⊆ ([0,1,2,3] : List Nat) := by decide
  have ordinary : (ring true true).2.vars ⊆ ([0,1,2,3] : List Nat) := by decide
  have same := ready_agree (g := parity) (f := (ring true true).2) (ns := ns) (ms := bounded)
    (fun v used => agree v (affine used)) (fun v used => agree v (ordinary used))
  rw [same]
  have shape : bounded = supportOf (ns.contains 0) (ns.contains 1) (ns.contains 2) (ns.contains 3) := by
    cases h0 : ns.contains 0 <;> cases h1 : ns.contains 1 <;>
      cases h2 : ns.contains 2 <;> cases h3 : ns.contains 3 <;>
      simp only [bounded,supportOf,List.filter_cons,List.filter_nil,h0,h1,h2,h3,Bool.false_eq_true,
        ite_true,ite_false,List.cons_append,List.nil_append,List.append_nil]
  rw [shape]
  exact finite_obstruction ..

/-- info: ([[(2, true), (3, true)]], [[(0, false), (1, true)]]) -/
#guard_msgs in
#eval (rest [0,1] (ring false false).2,rest [2,3] (ring true false).2)

/-- info: (some true, some true, none) -/
#guard_msgs in
#eval (SharedFlip.direct (ring false false),SharedFlip.direct (ring true false),
  SharedFlip.direct (ring true true))

/-- info: (none, some true, some true) -/
#guard_msgs in
#eval (PairEquation.Fused.attempt (ring false false),SharedFlip.attempt (ring false false),
  SharedFlip.attempt (ring true false))

theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false :=
  ⟨attempt_preserves PairEquation.Controls.cyclic_entry_regression.1,
    attempt_preserves PairEquation.Controls.cyclic_entry_regression.2⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.RowValues.Selectors.Ownership.Feedback.Saturation.SharedScaffold.BinaryInterface.ProjectedHull.Repair.PairEquation.BlockRepair.Controls
