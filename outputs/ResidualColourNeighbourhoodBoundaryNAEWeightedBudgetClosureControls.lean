import ResidualColourNeighbourhoodBoundaryNAEWeightedBudgetClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetClosure

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def budgetNo : WeightedFormula := [
  ([(1,false),(4,false),(5,false)],2),
  ([(3,false),(4,true)],1),
  ([(3,false),(4,false),(5,false)],4),
  ([(1,false),(4,false)],3),
  ([(1,false),(2,true),(3,false)],2),
  ([(1,false),(2,true),(5,true)],2),
  ([(2,false),(4,false),(5,false)],2),
  ([(2,false),(5,true)],4),
  ([(1,false),(3,false),(4,true)],1),
  ([(3,false),(5,false)],1),
  ([(1,false),(3,true)],3),
  ([(3,false),(4,true),(5,false)],2),
  ([],10)]
def budgetSat : WeightedFormula := [
  ([(2,false),(3,true),(4,true)],3),
  ([(1,false),(4,true)],4),
  ([(1,false),(4,false),(5,false)],4),
  ([(2,false),(6,false)],1),
  ([(3,false),(5,false),(7,false)],4),
  ([(3,false),(5,false)],2),
  ([(1,false),(3,true),(7,true)],4),
  ([(2,false),(4,true),(5,false)],3),
  ([(3,false),(7,true)],4),
  ([(2,false),(3,false),(5,true)],2),
  ([],10)]

theorem no_budget_control :
    Bounded.solveBounded 4 budgetNo 12=none ∧
    Relations.solveRelations 3 budgetNo 12=none ∧
    solveBudget 3 budgetNo 12=some false := by decide +kernel

theorem sat_budget_control :
    Bounded.solveBounded 4 budgetSat 12=none ∧
    Relations.solveRelations 3 budgetSat 12=none ∧
    solveBudget 3 budgetSat 12=some true := by decide +kernel

theorem debit_makes_driver_available :
    (∀ r ∈ budgetNo, r.1.length = 2 → r.2 ≤ 12) ∧
    (BudgetRelation.rawAt (MassClosure.start budgetNo) 1 12).isSome=true := by decide +kernel

#print axioms no_budget_control
#print axioms sat_budget_control
#print axioms debit_makes_driver_available

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.BudgetClosure
