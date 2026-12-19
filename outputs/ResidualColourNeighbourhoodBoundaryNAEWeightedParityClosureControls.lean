import ResidualColourNeighbourhoodBoundaryNAEWeightedParityClosure
import ResidualColourNeighbourhoodBoundaryNAEWeightedFiveCycleBarrier

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityClosure

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def longNo : WeightedFormula := [
  ([(1,false),(2,false)],2),
  ([(2,false),(3,false)],2),
  ([(3,false),(4,false)],2),
  ([(4,false),(5,false)],2),
  ([(1,false),(5,false)],2),
  ([(1,false),(2,false),(3,false)],3),
  ([(1,false),(4,true),(7,false)],1),
  ([(3,false),(6,true)],1),
  ([(1,false),(3,false),(6,false)],2),
  ([(1,false),(4,true),(5,false)],2),
  ([(3,false),(4,true),(6,false)],1),
  ([(2,false),(4,true),(7,false)],3),
  ([(3,false),(5,false),(7,false)],3),
  ([(4,false),(6,false)],2),
  ([(1,false),(7,false)],1)]

def longSat : WeightedFormula := [
  ([(1,false),(2,false)],2),
  ([(2,false),(3,false)],2),
  ([(3,false),(4,false)],2),
  ([(4,false),(5,false)],2),
  ([(1,false),(5,false)],2),
  ([(2,false),(5,true),(6,true)],4),
  ([(4,false),(5,false),(7,false)],3),
  ([(4,false),(5,false),(6,true)],3),
  ([(4,false),(6,true),(7,false)],2),
  ([(1,false),(2,false),(4,true)],1),
  ([(3,false),(7,true)],2),
  ([(1,false),(2,false),(7,false)],3),
  ([(4,false),(7,false)],3),
  ([(3,false),(5,true),(7,false)],1),
  ([(3,false),(6,false)],1),
  ([(2,false),(3,false),(4,false)],3),
  ([(5,false),(7,true)],3)]

theorem five_cycle_resolved :
    4≤ParityAccount.scaledLower (MassClosure.start FiveCycleBarrier.doubledCycle) ∧
    solveParity 3 FiveCycleBarrier.doubledCycle 1=some false := by decide +kernel

theorem batch_no_control :
    TriangleClosure.solveTriangle 3 longNo 2=none ∧
    solveParity 3 longNo 2=some false := by decide +kernel

theorem batch_sat_control :
    TriangleClosure.solveTriangle 3 longSat 3=none ∧
    solveParity 3 longSat 3=some true := by decide +kernel

theorem simultaneous_pins :
    TriangleLower.scaledLower (MassClosure.start longSat)=0 ∧
    2≤(ParityAccount.pins (MassClosure.start longSat) 3).length ∧
    (ParityBatch.next 3 (MassClosure.start longSat)).isSome=true := by decide +kernel

#print axioms five_cycle_resolved
#print axioms batch_no_control
#print axioms batch_sat_control
#print axioms simultaneous_pins

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityClosure
