import ReplayDisjointPhase1774
import ResidualSemanticPivotMonochromaticHard

namespace CanonicalResidual.SemanticPivotFactor.Replay

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 3250000
set_option maxRecDepth 18000
attribute [local irreducible] HardImage.image

theorem twelve_same_incidence : denseControl.map (List.map Prod.fst) =
    MonochromaticLinearPadding.table.map (List.map Prod.fst) := by decide +kernel

theorem twelve_joint_covered : solveJoint denseControl = some true := by
  have erased : UniformAutarky.step denseControl true = [] := by decide +kernel
  have empty : UniformAutarky.round denseControl = [] := by rw [UniformAutarky.round,erased]; rfl
  have emptyFixed : UniformAutarky.round [] = [] := rfl
  have prepareEmpty : UniformAutarky.prepare denseControl = [] := by
    rw [UniformAutarky.prepare,Function.iterate_succ_apply,empty,Function.iterate_fixed emptyFixed]
  have wide : withinThree denseControl = true := by decide +kernel
  rw [solveJoint,ite_eq_left wide,prepareEmpty]
  decide +kernel

private def live : CNF Nat := [[(0,true)]]
private def impossible : CNF Nat := [[(0,true)],[(0,false)]]

theorem hard_controls : (HardImage.image live).Satisfiable ∧ ¬ (HardImage.image impossible).Satisfiable ∧
    solveJoint (HardImage.image live) = none ∧ solveJoint (HardImage.image impossible) = none := by
  refine ⟨(HardImage.image_sat live).mpr ?_,fun yes => ?_,HardImage.image_declines _,HardImage.image_declines _⟩
  · refine ⟨by simp [live],fun _ => true,rfl⟩
  · obtain ⟨_,a,model⟩ := (HardImage.image_sat impossible).mp yes
    cases bit : a 0 <;> simp [impossible,CNF.eval_cons,Clause.eval_cons,Literal.eval,bit] at model

end CanonicalResidual.SemanticPivotFactor.Replay
