import ResidualColourNeighbourhoodBoundaryNAEWeightedOpposedClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000

def widePair : WeightedFormula :=
  [([(0,true),(1,true),(2,true)],2), ([(0,true),(1,false),(2,false)],5)]

theorem wide_pair_transfer :
    rawAt widePair 0=some [([(1,true),(2,true)],2), ([(0,true),(1,false),(2,false)],3)] := by decide +kernel

def opposedNo : WeightedFormula :=
  [([(6,false),(5,true)],3),
   ([(4,true),(3,true),(5,false)],1),
   ([(6,true),(3,false)],3),
   ([(3,true),(2,true),(1,true)],1),
   ([(5,false),(3,false)],1),
   ([(3,false),(5,false),(4,false)],1),
   ([(2,false),(1,true)],3),
   ([(1,false),(4,false)],1),
   ([(4,true),(2,true)],1),
   ([(4,false),(2,true)],1),
   ([(6,false),(3,true),(2,true)],4),
   ([(1,true),(2,false),(3,true)],1)]

def opposedSat : WeightedFormula :=
  [([(5,false),(4,false)],4),
   ([(4,false),(2,true),(1,true)],3),
   ([(1,false),(4,true)],2),
   ([(5,false),(3,true),(2,true)],4),
   ([(1,false),(2,false),(4,true)],3),
   ([(2,true),(1,true)],2),
   ([(1,false),(4,true),(2,true)],1),
   ([(2,false),(4,false)],1)]

theorem opposed_no_control :
    Bounded.solveBounded 4 opposedNo 0=none ∧
    Sharing.solveCompacted 3 opposedNo 0=none ∧
    solveOpposed 3 opposedNo 0=some false := by decide +kernel

theorem opposed_sat_control :
    Bounded.solveBounded 4 opposedSat 0=none ∧
    Sharing.solveCompacted 3 opposedSat 0=none ∧
    solveOpposed 3 opposedSat 0=some true := by decide +kernel

theorem opposed_control_semantics :
    ¬FeasibleAt opposedNo 0 ∧ FeasibleAt opposedSat 0 :=
  ⟨fun h=>Bool.false_ne_true ((solve_opposed_exact 3 opposedNo 0 false opposed_no_control.2.2).mpr h),
   (solve_opposed_exact 3 opposedSat 0 true opposed_sat_control.2.2).mp rfl⟩

#print axioms wide_pair_transfer
#print axioms opposed_no_control
#print axioms opposed_sat_control
#print axioms opposed_control_semantics

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Opposed

