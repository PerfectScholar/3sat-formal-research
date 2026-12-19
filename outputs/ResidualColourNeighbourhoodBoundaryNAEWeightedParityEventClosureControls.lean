import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure

open CanonicalResidual.NAE.QuadraticStar.Batch

set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

def sharedChoice : EventCfg :=
  ([],[[[((1,2),false),((2,3),false)],[((1,4),true),((4,3),true)]]])

theorem indirect_relation :
    ((1,3),false) ∉ sharedChoice.2.flatten.flatten ∧
    ((1,3),false) ∈ (ParityCore.Trace.EventClosure.fastCloseWith [((1,3),false)] sharedChoice).1 := by decide +kernel

def interactionNo : WeightedFormula := [
  ([(4,false),(6,false)],1),
  ([(2,false),(6,true)],1),
  ([(2,false),(5,true)],1),
  ([(3,false),(5,false)],1),
  ([(3,false),(4,false)],1),
  ([(3,false),(6,false)],1),
  ([(3,false),(7,false)],1),
  ([(6,false),(7,false)],1),
  ([(4,false),(5,false)],1),
  ([(5,false),(7,false)],1),
  ([(2,false),(7,true)],1),
  ([(1,false),(2,true)],1),
  ([(1,false),(4,false)],1),
  ([(1,false),(6,false)],1),
  ([(5,false),(6,false)],1),
  ([(1,false),(5,false)],1)]

theorem interaction_resolved :
    ParityEventEntry.solveEvents 3 interactionNo 4=none ∧
    solveClosed 3 interactionNo 4=some false := by decide +kernel

def wideOne : WeightedFormula := [([(1,true),(2,true),(3,true)],1)]

theorem contracted_wide_controls :
    solveConfig 3 wideOne ([((1,2),false),((2,3),false)],[])=some false ∧
    solveConfig 3 wideOne ([((1,2),true)],[])=some true := by decide +kernel

#print axioms indirect_relation
#print axioms interaction_resolved
#print axioms contracted_wide_controls

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure
