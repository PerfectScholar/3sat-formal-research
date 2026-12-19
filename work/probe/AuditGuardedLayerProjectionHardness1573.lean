import ResidualGuardedLayerProjectionHardnessNative

namespace CanonicalResidual.GuardedLayerCut.ProjectionHardness.Controls

open Cslib.Logic.PL

theorem sat_input_nonbinary :
    Domain (reduce [[(0,true)]]) ∧ ¬ BinaryProjection (reduce [[(0,true)]]) := by
  refine ⟨reduce_in_domain _,fun projected => (binary_exact _).mp projected ?_⟩
  exact ⟨fun _ => true,by decide +kernel⟩

theorem unsat_input_total : Domain (reduce [[]]) ∧ Total (reduce [[]]) := by
  refine ⟨reduce_in_domain _,(total_exact _).mpr ?_⟩
  rintro ⟨a,good⟩
  simp [CNF.eval_cons,Clause.eval_nil] at good

end CanonicalResidual.GuardedLayerCut.ProjectionHardness.Controls

#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.project_cut
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.frame_width
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.layered_width
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.dual_exact
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.conversion_sat
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.reduce_layered
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.projection_formula
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.binary_of_total
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.paint_flag
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.paint_core
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.reduce_always_sat
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.total_exact
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.binary_exact
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.dual_poly
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.plan_poly
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.ports_poly
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.query_poly
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.reduce_poly
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.reduce_in_domain
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.total_coNP_hard
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.binary_coNP_hard
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.P_eq_NP_of_total_test
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.P_eq_NP_of_binary_test
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.P_eq_NP_of_complete_binary_compiler
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.Controls.sat_input_nonbinary
#print axioms CanonicalResidual.GuardedLayerCut.ProjectionHardness.Controls.unsat_input_total
