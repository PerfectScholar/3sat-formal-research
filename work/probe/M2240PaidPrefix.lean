import ResidualNAEQuadraticCliqueDensePairsSoftBudget
import ResidualNAEQuadraticCliqueDensePairsSoftCharges

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock

open Cslib.Logic.PL Cslib.Complexity
open ParityCore (Capacities Account)
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)

set_option maxHeartbeats 5200000

private def limit (e : Energy) : Nat := 2*(strength (Budget.normalize e).2).natAbs

def AboveFloor (e : Energy) : Prop :=
  -((Budget.edgeMass (Budget.normalize e).2 : Nat) : Int) ≤ (Budget.normalize e).1

private def Within (cs : Capacities) (bound : Nat) : Prop := ∀ r ∈ cs, r.2 ≤ bound

private def capacity (r : Coupling) : ParityCore.Capacity := ((r.1,Budget.preferred r),2*r.2.natAbs)

private theorem initial_eq {xs : List Coupling} (clean : Fixed.Canonical xs) :
    ParityCore.initial xs = xs.map capacity := by
  have all := List.filter_eq_self.mpr (fun r h => bne_iff_ne.mpr (clean.2 r h).1.ne)
  unfold ParityCore.initial
  rw [all]
  apply List.filter_eq_self.mpr
  intro r used
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp used
  simp [ParityCore.positive,(clean.2 s hs).2]

#check initial_eq
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.SoftLock
