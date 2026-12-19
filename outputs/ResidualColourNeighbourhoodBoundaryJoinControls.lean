import ResidualColourNeighbourhoodBoundaryJoin

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join

open Cslib.Logic.PL
open Cslib.Complexity
open AffineRows (Equations)
open AffineClauseLearning (pin)
open AffineRelativeBasis (holds_append)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream (Table)

set_option maxRecDepth 18000
set_option maxHeartbeats 1200000

private def disjunction : Table := fromSystems [[pin (0,true)],[pin (1,true)]]
private def leftOff : Table := fromSystems [[pin (0,false)]]
private def rightOff : Table := fromSystems [[pin (1,false)]]

theorem context_collapses_overlapping_alternatives :
    (compress disjunction).2 = false ∧
      (refine (commonBase [disjunction,leftOff]) [disjunction,leftOff]).all Prod.snd = true := by
  decide

theorem context_join_decides_opposite_cases :
    solveTables [disjunction,leftOff] = some true ∧
      solveTables [disjunction,leftOff,rightOff] = some false := by
  decide

private def colourEdge : Site := (([0,1],[(0,1)]),[0,1])
private def binaryPalette : Site := (([0,1],[]),[0,1])

theorem graph_sites_join :
    solve [colourEdge,binaryPalette] = some true := by
  decide

#print axioms context_collapses_overlapping_alternatives
#print axioms context_join_decides_opposite_cases
#print axioms graph_sites_join

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join
