import ResidualColourNeighbourhoodBoundaryNAEWeightedTriangleClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def triangleNo : WeightedFormula := [
  ([(1,false),(2,false)],2),
  ([(1,false),(3,false)],2),
  ([(2,false),(3,false)],2),
  ([(6,false),(7,false)],3),
  ([(3,false),(4,false),(5,false)],2),
  ([(4,false),(6,true)],2),
  ([(1,false),(7,false)],3),
  ([(5,false),(7,true)],1),
  ([(5,false),(7,false)],1),
  ([(2,false),(3,false),(7,true)],3),
  ([(1,false),(5,false),(7,false)],1),
  ([(1,false),(4,false),(5,false)],2),
  ([(3,false),(4,false),(5,true)],3),
  ([(2,false),(4,true),(5,true)],2),
  ([(4,false),(5,true)],1),
  ([(2,false),(4,true),(7,false)],3),
  ([(1,false),(5,true),(7,true)],1)]

def triangleSat : WeightedFormula := [
  ([(1,false),(2,false)],2),
  ([(1,false),(3,false)],2),
  ([(2,false),(3,false)],2),
  ([(1,false),(2,false),(4,true)],3),
  ([(2,false),(3,true)],3),
  ([(1,false),(3,true),(5,true)],3),
  ([(2,false),(3,true),(4,false)],1),
  ([(1,false),(3,false),(5,true)],2),
  ([(1,false),(4,false),(5,true)],1),
  ([(1,false),(3,false),(4,false)],2),
  ([(4,false),(5,true)],2),
  ([(2,false),(4,true)],6),
  ([(1,false),(2,false),(3,true)],3),
  ([(2,false),(3,false),(5,false)],4),
  ([(1,false),(3,true),(4,false)],3),
  ([(3,false),(4,true),(5,false)],1)]

theorem triangle_no_control :
    BudgetClosure.solveBudget 3 triangleNo 4=none ∧
    solveTriangle 3 triangleNo 4=some false := by decide +kernel

theorem triangle_sat_control :
    BudgetClosure.solveBudget 3 triangleSat 6=none ∧
    solveTriangle 3 triangleSat 6=some true := by decide +kernel

theorem hidden_debit :
    debit (MassClosure.start triangleNo)=0 ∧
    TriangleLower.scaledLower (MassClosure.start triangleNo)=4 ∧
    (∀ r ∈ MassClosure.start triangleNo, r.1.length=2 → r.2≤4) ∧
    (TriangleRelation.next 4 (MassClosure.start triangleNo)).isSome=true := by decide +kernel

#print axioms triangle_no_control
#print axioms triangle_sat_control
#print axioms hidden_debit

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.TriangleClosure
