import ResidualColourNeighbourhoodBoundaryNAEEdgeLocalSolve

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeLocalSolver

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.LowOccurrence
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient
open CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure

set_option maxRecDepth 17000
set_option maxHeartbeats 2000000

private def nested : Formula :=
  [[(0,true),(5,true),(6,true)],[(3,true),(5,false),(6,false)],
   [(3,true),(5,true),(6,false)],[(4,true),(5,false),(6,true)],
   [(1,true),(3,false),(4,false)],[(1,true),(3,true),(4,false)],
   [(2,true),(3,false),(4,true)]]

private def afterOuter : Formula :=
  [[(3,true),(0,true),(4,true)],[(1,true),(3,false),(4,false)],
   [(1,true),(3,true),(4,false)],[(2,true),(3,false),(4,true)]]

theorem nested_exposes_new_edge :
    decode nested (EdgeQuotientSolver.inferredMask nested) = none ∧
    tryPair nested 3 4 = none ∧
    CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.locate nested = some (afterOuter,[5,6]) ∧
    CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.locate afterOuter = some ([[(1,true),(0,true),(2,true)]],[3,4]) := by
  decide +kernel

private def refused : Formula :=
  [[(0,true),(20,true),(21,true)],[(10,true),(20,false),(21,false)],
   [(11,true),(20,true),(21,false)],[(12,true),(20,false),(21,true)]]

theorem shared_exterior_does_not_block :
    tryPair (nested ++ refused) 20 21 = none ∧
    (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run (nested ++ refused)).1 = refused ∧ CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.locate refused = none := by
  decide +kernel

private def longAnchor : Nat := 2^14

private def repeatedAnchor : Formula :=
  [[(longAnchor,true),(10,true),(11,true)],[(1,true),(10,true),(11,true)],
   [(2,true),(10,true),(11,true)],[(3,true),(10,true),(11,true)],
   [(longAnchor,true),(10,true),(11,false)],[(4,true),(10,true),(11,false)],
   [(5,true),(10,true),(11,false)],[(6,true),(10,true),(11,false)]]

private def repeatedAnchorDecoded : Formula :=
  (localDecode repeatedAnchor [10,11]).getD []

theorem fewer_rows_can_use_more_bits :
    localDecode repeatedAnchor [10,11] = some repeatedAnchorDecoded ∧
      repeatedAnchorDecoded.length < repeatedAnchor.length ∧
      (encCNF repeatedAnchor).length < (encCNF repeatedAnchorDecoded).length := by
  decide +kernel

theorem repeated_anchor_bit_counts :
    (encCNF repeatedAnchor).length = 1112 ∧ (encCNF repeatedAnchorDecoded).length = 1210 := by
  decide +kernel

theorem raw_nested_sat : solveCNF (rawColourQuery (graph (bank nested))) = some true := by
  have width : nested.IsExactThreeDistinct := (EUThreeSAT.syntaxCheck_iff _).mp (by decide)
  have empty : (CanonicalResidual.NAE.LowOccurrence.RetainedBoundary.EdgeQuotient.LocalClosure.run nested).1 = [] := by decide +kernel
  have ready : EdgeQuotientSolver.solveDecoded [] = some true := rfl
  simp only [raw_image_replay width,solveSource,solveReduced,empty,ready,Option.orElse_some]

#print axioms nested_exposes_new_edge
#print axioms shared_exterior_does_not_block
#print axioms raw_nested_sat
#print axioms fewer_rows_can_use_more_bits
#print axioms repeated_anchor_bit_counts

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored.Transversal.Triangle.ComponentMass.ColourObstruction.StarHorn.Probe.Joint.EdgeClosure.Saturation.NeighbourhoodBoundary.Join.NAEBarrier.GraphImage.Recovery.EdgeLocalSolver

