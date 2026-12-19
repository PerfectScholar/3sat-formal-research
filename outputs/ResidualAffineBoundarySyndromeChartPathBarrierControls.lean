import ResidualAffineBoundarySyndromeChartPathBarrierNative
import ResidualAffineBoundarySyndromeChartFusionControls

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier.Controls

open Cofactor (Assignment)
open Cslib.Logic.PL
open AffineRows (Eqn)

theorem recovers_three_tables :
    tables 5 = [Fusion.Controls.leftTable,Fusion.Controls.centerTable,Fusion.Controls.endTable] := by
  decide +kernel

theorem full_affine_capacity {m width arity : Nat} (hm : 3 ≤ m) (readable : 3 ≤ width) (positive : 1 ≤ arity)
    (built : AffineBuild m width arity (sources m)) : m-2 ≤ arity*(width-2) := by
  by_contra limit
  exact full_affine_unbuildable hm readable positive (by omega) built

theorem width_three_requires_unbounded_arity {arity : Nat} (positive : 1 ≤ arity) :
    let m := arity+3
    (tables m).length = arity+1 ∧ ¬ AffineBuild m 3 arity (sources m) := by
  dsimp only
  refine ⟨?_,full_affine_unbuildable (by omega) (by omega) positive ?_⟩
  · rw [tables_count (by omega)]
    omega
  · simp

theorem width_tradeoff_example :
    (tables 10).length = 8 ∧ ¬ AffineBuild 10 5 2 (sources 10) ∧
      AffineOwn (fun _ : Fin 1 => (⟨[0],false⟩ : Eqn)) (Blocks 10 (sources 10)) := by
  refine ⟨tables_count (m := 10) (by decide),full_affine_unbuildable (by decide)
    (by decide) (by decide) (by decide),?_⟩
  intro a b same
  have guard : a 0 = b 0 := by
    have atZero := congrFun same (0 : Fin 1)
    simpa [affineRead,Bool.zero_eq_false] using atZero
  rw [full_blocks (by decide : 3 ≤ 10),full_blocks (by decide : 3 ≤ 10),guard]

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome.Repair.Charts.Prune.Normalize.Fusion.PathBarrier.Controls
