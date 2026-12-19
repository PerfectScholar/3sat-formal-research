import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourRawNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 36000
set_option maxHeartbeats 14000000

private def irregular : ColourGraph := ([29,17,11,29],[(11,29),(17,11),(29,17),(11,29)])

private theorem irregular_incident : Incident irregular := by
  intro v hv
  simp only [irregular,List.mem_cons,List.not_mem_nil,or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact ⟨(11,29),by decide,Or.inr rfl⟩
  · exact ⟨(17,11),by decide,Or.inl rfl⟩
  · exact ⟨(11,29),by decide,Or.inl rfl⟩
  · exact ⟨(11,29),by decide,Or.inr rfl⟩

theorem reconstructor_keeps_unsorted_binary_labels_and_duplicate_edges :
    paritySource (rawColourQuery irregular) = colourQuery irregular ∧
      (paritySource (rawColourQuery irregular)).1.map AffineEquation.vars =
        [[51,52,53],[33,34,35],[87,88,89]] ∧
      (paritySource (rawColourQuery irregular)).2.length = 12 := by
  have same := raw_colour_source_exact irregular_incident
  refine ⟨same,?_⟩
  rw [same]
  exact ⟨rfl,rfl⟩

private def isolated : ColourGraph := ([19],[])

theorem isolated_vertex_exposes_the_projection_boundary :
    paritySource (rawColourQuery isolated) = ([],[]) ∧ (colourQuery isolated).1.length = 1 := by
  decide +kernel

#guard paritySource (rawColourQuery irregular) == colourQuery irregular
#guard (rawColourQuery irregular).length == 24
#guard solvePureRepair (paritySource (rawColourQuery irregular)) == none
#eval ((rawColourQuery irregular).length,(paritySource (rawColourQuery irregular)).1.map AffineEquation.vars,
  (paritySource (rawColourQuery irregular)).2.length,solvePureRepair (paritySource (rawColourQuery irregular)))
#eval ((paritySource (rawColourQuery isolated)).1.length,(colourQuery isolated).1.length)

#print axioms raw_colour_equations
#print axioms raw_colour_retains_edges
#print axioms raw_colour_prepared
#print axioms raw_colour_projects_no_names
#print axioms normalize_colour_copies
#print axioms raw_colour_source_exact
#print axioms raw_colour_query_poly
#print axioms raw_hard_image_poly
#print axioms raw_hard_source
#print axioms raw_hard_image_closed
#print axioms colour_to_raw_closed_defects
#print axioms three_sat_to_raw_closed_defects
#print axioms raw_closed_defects_npHard
#print axioms P_eq_NP_of_raw_closed_defect_solver
#print axioms reconstructor_keeps_unsorted_binary_labels_and_duplicate_edges
#print axioms isolated_vertex_exposes_the_projection_boundary

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
