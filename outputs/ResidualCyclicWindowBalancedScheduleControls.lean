import ResidualCyclicWindowBalancedScheduleNative

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule

open Cslib.Logic.PL

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

private def cycleRows : Formula :=
  (List.range 4).map fun v => [(v,true),(v,false),((v+1)%4,true)]

private def repeatedCycle : CopyQuery := (cycleRows ++ cycleRows,List.range 4,[])

theorem repeatedCycle_certified : repeatedCycle ∈ cyclicWiredSAT := by
  change copyCertificate repeatedCycle = true ∧ (wiredFormula repeatedCycle).Satisfiable
  exact ⟨by decide,⟨fun _ => false,by decide⟩⟩

theorem schedule_three_outcomes :
    wireExecute 0 repeatedCycle = none ∧ wireExecute 1 repeatedCycle = some true ∧
    wireExecute 0 (presentForReduction [[(0,true)],[(0,false)]]) = some false := by
  simp only [wireExecute_agrees]
  decide
#eval (wireExecute 0 repeatedCycle,wireExecute 1 repeatedCycle,
  wireExecute 0 (presentForReduction [[(0,true)],[(0,false)]]))

#print axioms repeatedCycle_certified
#print axioms schedule_three_outcomes

end CanonicalResidual.SettledCutBarriers.CyclicWindow.BalancedSplit.Schedule
