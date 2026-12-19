import ResidualHornSharedProductCoordinateLiftNative

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates

open Cslib.Logic.PL Cslib.Complexity
open Cofactor (Assignment)
open SharedJoinHardness (Frames)

set_option maxHeartbeats 4000000
set_option maxRecDepth 22000

private def ternary : Frames := ([[(0,true),(1,true)],[(0,true),(2,true)]],[⟨[0,1,2],false⟩])

theorem ternary_reduces_basis_and_shares_clause :
    (AliasQuotient.normal ternary).2.any (fun e => e.vars.length == 3) = true ∧
    (coordinateNames ternary).length = 3 ∧ (makeKernel ternary).1 = [0,1] ∧
    (expanded ternary).length = 1 ∧ (job (makeKernel ternary)).2.1.length = 1 ∧
    solve ternary = some true := by decide +kernel

private def inconsistent : Frames := ([[(2,true)],[(0,false)],[(1,false)]],[⟨[0,1,2],false⟩])

theorem substitution_refutes_inconsistent_reads :
    XORSAT.solve inconsistent.2 = true ∧ XORSAT.solve (makeKernel inconsistent).2 = false ∧
    tryKernel inconsistent = some false := by decide +kernel

private def spurious : Assignment := fun i => i == product 0 1

theorem affine_kernel_still_admits_incorrect_products :
    (makeKernel ternary).2.Holds spurious ∧ ¬ Coupled (makeKernel ternary).1 spurious := by
  have checked : AffineRows.test (makeKernel ternary).2 spurious = true := by decide +kernel
  refine ⟨(AffineRows.test_exact ..).mp checked,?_⟩
  intro coupled
  have names : (makeKernel ternary).1 = [0,1] := ternary_reduces_basis_and_shares_clause.2.2.1
  have fact := coupled 0 (by rw [names]; simp) 1 (by rw [names]; simp)
  exact (by decide : spurious (product 0 1) ≠ spurious (single 0) * spurious (single 1)) fact

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Coordinates
