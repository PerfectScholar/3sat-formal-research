import ResidualColourNeighbourhoodBoundaryNAEWeightedBoundedPivotClosureNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedTripleClosureControls

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

theorem raw_three_same (f : WeightedFormula) (v : Nat) : rawAt 3 f v=Closure.rawAt f v := by
  by_cases h : degree f v≤3
  · simp [rawAt,h]
  · cases e : Closure.rawAt f v with
    | none => simp [rawAt,h]
    | some out => exact (h (Closure.raw_eligible f out v e).2).elim

theorem tick_three_same : tick 3=Closure.tick := by
  funext f
  unfold tick Closure.tick
  rw [raw_three_same]
  rfl

theorem core_three_same (f : WeightedFormula) : core 3 f=Closure.core f := by
  unfold core Closure.core
  rw [tick_three_same]

def fourNo : WeightedFormula :=
  [([(4,false),(3,false)],1),
   ([(1,false),(2,false)],1),
   ([(1,false),(2,true)],3),
   ([(1,true),(4,true)],2),
   ([(4,false),(1,true)],2),
   ([(3,true),(4,true)],1),
   ([(1,true),(4,true),(3,true)],1),
   ([(2,false),(1,true),(4,false)],2)]

def fourSat : WeightedFormula :=
  [([(2,true),(1,false),(4,true)],2),
   ([(3,false),(1,false),(2,true)],1),
   ([(5,false),(2,false),(1,true)],2),
   ([(3,true),(5,false)],3),
   ([(4,true),(3,true),(2,false)],1),
   ([(5,false),(2,true),(1,false)],2),
   ([(2,true),(5,true),(3,false)],3),
   ([(4,false),(5,false)],3),
   ([(5,true),(4,true)],3),
   ([(3,false),(4,false)],2)]

theorem four_no_control :
    solvePositive fourNo 0=none ∧ solveBounded 3 fourNo 0=none ∧
      core 4 fourNo=[([],3)] ∧ solveBounded 4 fourNo 2=some false ∧
      solveBounded 4 fourNo 3=some true := by decide +kernel

theorem four_sat_control :
    solvePositive fourSat 0=none ∧ solveBounded 3 fourSat 0=none ∧
      degree (Closure.start fourSat) 1=4 ∧
      degree (tick 4 (Closure.start fourSat)) 3=4 ∧
      degree ((tick 4)^[2] (Closure.start fourSat)) 5=4 ∧
      core 4 fourSat=[] ∧ solveBounded 4 fourSat 0=some true := by decide +kernel

#print axioms core_three_same
#print axioms four_no_control
#print axioms four_sat_control

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.Bounded

