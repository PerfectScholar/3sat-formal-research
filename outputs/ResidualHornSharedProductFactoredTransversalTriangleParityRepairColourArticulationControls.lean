import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourArticulationNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction

open Cslib.Logic.PL

set_option maxRecDepth 35000
set_option maxHeartbeats 13000000

private def bowTie : ColourGraph := ([0,1,2,3,4],[(0,1),(0,2),(1,2),(0,3),(0,4),(3,4)])

private def joinedClique : ColourGraph :=
  ([0,1,2,3,4,5],[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(0,5),(4,5)])

private def broken := ((colourQuery bowTie).1,(colourQuery bowTie).2 ++ [[(0,true),(4,true)]])

theorem articulation_controls_have_expected_arithmetic :
    combinePieceCounts [6,6] = 12 ∧ combinePieceCounts [6,6,6] = 24 ∧
      reportPieceCounts [some 6,none] = none := by decide

theorem bow_tie_raw_has_a_model : (rawColourQuery bowTie).Satisfiable :=
  ⟨fun v => !([0,4,8,10,14].contains v),rfl⟩

#guard readColourGraph (paritySource (rawColourQuery bowTie)) == some bowTie
#guard readColourGraph (paritySource (rawColourQuery joinedClique)) == some joinedClique
#guard readColourGraph broken == none
#guard (ColourApexFold.CutFactor.factor bowTie).map List.length == [3,3]
#guard (ColourApexFold.CutFactor.factor joinedClique).length == 2
#eval ((ColourApexFold.CutFactor.factor bowTie).map List.length,solveColourCutCNF (rawColourQuery bowTie),
  (ColourApexFold.CutFactor.factor joinedClique).map List.length,solveColourCut (paritySource (rawColourQuery joinedClique)))

#print axioms articulation_pinned_equiv
#print axioms articulation_colouring_equiv
#print axioms articulation_count
#print axioms factor_count
#print axioms combine_piece_counts
#print axioms read_colour_checked
#print axioms read_colour_exact
#print axioms read_raw_colour_incident
#print axioms read_colour_recovers
#print axioms read_colour_graph_poly
#print axioms count_with_exact
#print axioms count_colour_cut_cnf_exact
#print axioms count_colour_cut_cnf_poly
#print axioms solve_colour_cut_cnf_exact
#print axioms solve_colour_cut_cnf_poly
#print axioms articulation_controls_have_expected_arithmetic
#print axioms bow_tie_raw_has_a_model

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction
