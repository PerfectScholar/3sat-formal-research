import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleFusionNative

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

def positiveTriple : WeightedFormula :=
  [([(0,true),(1,true),(2,true)],8),
   ([(1,true),(3,true)],8),
   ([(0,true),(2,true),(3,true)],8),
   ([(0,true),(4,true)],8),
   ([(1,true),(2,true),(4,true)],8)]

theorem positive_triple_control :
    solve positiveTriple 0=none ∧ solveAugmented positiveTriple 0=some true := by decide +kernel

theorem positive_triple_exact : FeasibleAt positiveTriple 0 :=
  (solve_augmented_exact positiveTriple 0 true positive_triple_control.2).mp rfl

#print axioms positive_triple_control
#print axioms positive_triple_exact

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple

