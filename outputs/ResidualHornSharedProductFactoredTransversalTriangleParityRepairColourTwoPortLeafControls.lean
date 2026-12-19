import ResidualHornSharedProductFactoredTransversalTriangleParityRepairColourTwoPortLeafNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.LeafPorts

open Cslib.Logic.PL


set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private def singleEdge : ColourGraph := ([6,18],[(6,18)])

theorem leaf_profiles_replay :
    boundedCount 2 (outside singleEdge,ports,true) = some 2 ∧
      boundedCount 2 (outside singleEdge,ports,false) = some 3 := by decide +kernel

#print axioms outside_phase_exact
#print axioms valid_split
#print axioms exterior_eq
#print axioms separated_exact
#print axioms host_exact
#print axioms hard_outside_phase
#print axioms selected_split
#print axioms raw_reads_selected_cut
#print axioms raw_outside_phase_exact
#print axioms raw_poly
#print axioms raw_exact
#print axioms raw_has_selected_cut
#print axioms selected_raw_reduction
#print axioms selected_raw_npHard
#print axioms three_sat_to_selected_raw
#print axioms leaf_phase_reduction
#print axioms leaf_phase_npHard
#print axioms P_eq_NP_of_exterior_counter
#print axioms leaf_profiles_replay


end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.TwoPortCount.LeafPorts


