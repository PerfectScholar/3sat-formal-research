import ResidualColourNeighbourhoodBoundaryNAEWeightedParitySaturation
import ResidualColourNeighbourhoodBoundaryNAEWeightedFiveCycleBarrier

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation

open Cslib.Logic.PL
open CanonicalResidual.NAE.QuadraticStar.Batch
open FiveCycleBarrier (edge)

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

def completeFive : WeightedFormula :=
  [edge 1 2,edge 2 3,edge 3 4,edge 4 5,edge 5 1,
   edge 1 3,edge 3 5,edge 5 2,edge 2 4,edge 4 1]

theorem complete_lower (a : Nat→Bool) : 4≤cost completeFive a := by
  cases a1 : a 1 <;> cases a2 : a 2 <;> cases a3 : a 3 <;> cases a4 : a 4 <;> cases a5 : a 5 <;>
    simp [completeFive,edge,cost,penalty,Clause.eval_cons,Clause.eval_nil,Literal.eval,a1,a2,a3,a4,a5]

theorem complete_account :
    ParityAccount.scaledLower completeFive=4 ∧
    (ParityAccount.account completeFive).2=[] ∧
    ((trace completeFive).2.map (fun e=>e.2.length))=[5,5] := by decide +kernel

theorem complete_pending :
    ParityClosure.solveParity 3 completeFive 2=none := by decide +kernel

theorem incompatible_events :
    ¬ ∃ a : Nat→Bool, ∀ e∈(trace completeFive).2,ParityCore.Trace.badCount (ParityCore.badPin a) e.2=1 := by
  rintro ⟨a,events⟩
  have g : Good completeFive := by
    intro r rm
    simp [completeFive,edge] at rm
    rcases rm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have floor : 2*(2:Int)=ParityAccount.scaledLower completeFive := by rw [complete_account.1]; decide
  have residual : ParityCore.cost (ParityCore.badPin a) (ParityAccount.account completeFive).2=0 := by
    rw [complete_account.2.1]
    rfl
  have zero : cost (wide completeFive) a=0 := by rfl
  obtain ⟨b,paid⟩ := (saturation_exact completeFive 2 g floor).mpr ⟨a,residual,events,zero⟩
  have lower := complete_lower b
  omega

#print axioms complete_lower
#print axioms complete_account
#print axioms complete_pending
#print axioms incompatible_events

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParitySaturation
