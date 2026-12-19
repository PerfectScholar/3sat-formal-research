import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourCounting

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion.PairCompatibility.ObservedColour (Color)

set_option maxRecDepth 34000
set_option maxHeartbeats 12000000

private def repeatedEdge : ColourGraph := ([0,1],[(0,1),(1,0),(0,1)])
private def path : ColourGraph := ([0,1,2],[(0,1),(1,2)])
private def isolated : ColourGraph := ([0],[])

theorem isolated_zero_world_has_no_selected_colour :
    ColourModel isolated (fun _ => false) ∧ ¬ ∃ c : Color, ∀ d : Color, false = decide (d ≠ c) := by
  refine ⟨⟨?_,rfl⟩,by decide +kernel⟩
  intro e used
  have eq : e = colourEquation 0 := by simpa [isolated,colourQuery] using used
  subst e
  rfl

#guard solveParityDefects (paritySource (rawColourQuery repeatedEdge)) == none
#guard solveSharedParity (paritySource (rawColourQuery repeatedEdge)) == some true
#guard solveSharedParity (paritySource (rawColourQuery path)) == none
#eval (solveParityDefects (paritySource (rawColourQuery repeatedEdge)),
  solveSharedParity (paritySource (rawColourQuery repeatedEdge)),
  solveSharedParity (paritySource (rawColourQuery path)))

#print axioms adjacent_colour_clause
#print axioms colour_matching_overlap
#print axioms colour_matching_declines
#print axioms hard_image_matching_declines
#print axioms raw_hard_entry_reaches_dual_count
#print axioms colour_vertex_has_one_false
#print axioms colour_model_decodes
#print axioms colour_model_encodes
#print axioms colour_worlds_equiv
#print axioms exact_survival_counts_colourings
#print axioms raw_hard_surviving_count
#print axioms isolated_zero_world_has_no_selected_colour

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
