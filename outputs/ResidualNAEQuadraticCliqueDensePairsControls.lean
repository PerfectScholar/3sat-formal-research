import ResidualNAEQuadraticCliqueDensePairsTriangles
import ResidualNAEQuadraticCliqueDensePairsNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.Controls

open Iteration (Feasible)
open Recover

private def triangle (target : Int) : Energy :=
  (target,[((1,2),3),((1,3),-2),((2,3),1)])

private def fivePorts : List Nat := [0,2,4,16,18]

theorem padded_thresholds : Feasible (pad (triangle (-6))) ∧ ¬ Feasible (pad (triangle (-7))) := by
  rw [pad_exact,pad_exact]
  constructor
  · refine ⟨fun v => decide (v ≠ 2),?_⟩
    norm_num [triangle,energyCost,couplingCost,product,spin]
  · intro ⟨a,h⟩
    change energyCost a (triangle (-7)).2 ≤ (-7 : ℚ) at h
    cases h₁ : a 1 <;> cases h₂ : a 2 <;> cases h₃ : a 3 <;>
      norm_num [triangle,energyCost,couplingCost,product,spin,h₁,h₂,h₃] at h

#guard (liveNames (pad (triangle (-6))).2).length == 38
#guard (pad (triangle (-6))).2.length == 703
#guard (Recover.Cubic.next (pad (triangle (-6)))).isNone
#guard (ParityQuotient.reduce (pad (triangle (-6)))).isNone
#guard !Gauge.switchable true (PortPartition.outside fivePorts (pad (triangle (-6))).2)
#guard !Gauge.switchable false (PortPartition.outside fivePorts (pad (triangle (-6))).2)

#eval ((liveNames (pad (triangle (-6))).2).length,(pad (triangle (-6))).2.length,
  (Recover.Cubic.next (pad (triangle (-6)))).isNone,(ParityQuotient.reduce (pad (triangle (-6)))).isNone)

#print axioms padded_thresholds

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.DensePairs.Controls
