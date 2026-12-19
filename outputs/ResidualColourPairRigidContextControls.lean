import ResidualColourPairRigidContextDecision
import ResidualColourPairRigidAffineControls

namespace CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.Controls

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.AffineRows (Equations)

set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

private def base : Equations := [⟨[0,1],true⟩]

private def first : Choices :=
  ([⟨[0],false⟩,⟨[2],false⟩],[⟨[1],false⟩,⟨[2],true⟩])

private def second : Choices :=
  ([⟨[0],false⟩,⟨[3],false⟩],[⟨[2],true⟩,⟨[3],true⟩])

private def inverted : Choices :=
  ([⟨[2],false⟩,⟨[3],true⟩],[⟨[0],true⟩,⟨[3],false⟩])

private def source (broken : Bool) : ChoicesList :=
  [second] ++ (if broken then [inverted] else []) ++ [first,(base,base)]

theorem absolute_stalls :
    fuse first.1 first.2 = none ∧ fuse second.1 second.2 = none ∧ fuse inverted.1 inverted.2 = none := by
  decide +kernel

theorem next_pass (broken : Bool) :
    let qs := source broken
    let initial := initializes qs
    let updated := step (names qs) initial
    fuseUnder initial.1 second = none ∧
      (fuseUnder updated.1 second).isSome = true ∧
      second ∈ updated.2 := by
  cases broken <;> decide +kernel

theorem relative_verdicts :
    solveBoard (source false) = some true ∧ solveBoard (source true) = some false := by
  decide +kernel

theorem residual_choice : solveBoard [([⟨[0],false⟩],[⟨[1],false⟩])] = none := by
  decide +kernel

private def corner (x y : Bool) : Choices := ([⟨[0],x⟩],[⟨[1],y⟩])

private def threeCorners : ChoicesList := [corner false false,corner false true,corner true false]
private def fourCorners : ChoicesList := corner true true :: threeCorners

theorem fixed_point_ambiguity :
    (solveBoard threeCorners = none ∧ ∃ a,Models threeCorners a) ∧
      (solveBoard fourCorners = none ∧ ¬ ∃ a,Models fourCorners a) := by
  refine ⟨⟨by decide +kernel,?_⟩,⟨by decide +kernel,?_⟩⟩
  · refine ⟨fun _ => false,fun q used => ?_⟩
    simp only [threeCorners,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl | rfl <;> simp [corner,HoldsEither,AffineSystem.Holds,AffineEquation.Holds]
  · rintro ⟨a,model⟩
    have used : corner (!a 0) (!a 1) ∈ fourCorners := by
      cases a 0 <;> cases a 1 <;> decide
    have impossible := model _ used
    simp [corner,HoldsEither,AffineSystem.Holds,AffineEquation.Holds] at impossible

private theorem graph_entry (broken : Bool) :
    attempt (Forest.Controls.graph (true,broken),0) =
      solvePrepared (prepare (Forest.Controls.view (true,broken))) :=
  ite_eq_left (show shape (Forest.Controls.view (true,broken)) = true from
    Realize.view_shape (Forest.Controls.ordered (true,broken)))

private theorem old_graph_entry (broken : Bool) :
    Affine.attempt (Forest.Controls.graph (true,broken),0) =
      Affine.solvePrepared (prepare (Forest.Controls.view (true,broken))) :=
  ite_eq_left (show shape (Forest.Controls.view (true,broken)) = true from
    Realize.view_shape (Forest.Controls.ordered (true,broken)))

private theorem same_answer {p : Erase.Pattern} {b : Bool}
    (total : ∃ k,solvePrepared (prepare p) = some k)
    (old : Affine.solvePrepared (prepare p) = some b) : solvePrepared (prepare p) = some b := by
  obtain ⟨k,h⟩ := total
  have equal : k = b := Bool.eq_iff_iff.mpr ((solve_prepared_exact h).trans (Affine.solve_prepared_exact old).symm)
  exact equal ▸ h

attribute [local irreducible] Forest.Controls.view solvePrepared Affine.solvePrepared in
theorem cyclic_entry_regression :
    attempt (Forest.Controls.graph (true,false),0) = some true ∧
      attempt (Forest.Controls.graph (true,true),0) = some false := by
  have run (broken : Bool) : ∃ b,solvePrepared (prepare (Forest.Controls.view (true,broken))) = some b :=
    solve_prepared_total_of_absolute (Affine.Controls.cyclic_summaries broken)
  have oldYes := (old_graph_entry false).symm.trans Affine.Controls.cyclic_verdicts.1
  have oldNo := (old_graph_entry true).symm.trans Affine.Controls.cyclic_verdicts.2
  exact ⟨(graph_entry false).trans (same_answer (run false) oldYes),
    (graph_entry true).trans (same_answer (run true) oldNo)⟩

end CanonicalResidual.ColourApexFold.TerminalPadding.PairBank.Choice.PhaseComponents.Forced.Rigid.Forest.Affine.Contextual.Controls
