import ResidualConditionalHornGroupedAffineQuotientRecursionCompactAutarky
import ResidualSeedAutarkyCompactScanControls

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CompactAutarkyPreprocess.Controls

open Cslib.Logic.PL Cslib.Complexity
open SeedAutarky.Compact.Controls (repairable repairable_scan)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 42000
set_option maxHeartbeats 18000000

theorem repairable_old_stage :
    AutarkyPreprocess.reduce repairable = repairable ∧
    (parts repairable).length = 1 ∧ (selected repairable).length = 3 ∧
    TwoSAT.solve (frame repairable) = false := by decide +kernel

theorem repairable_reduce : reduce repairable = [] := by
  have pure : PureSweep.normalize repairable = repairable := by decide +kernel
  have empty : UniformAutarky.erase repairable.distinctVars repairable = [] := by decide +kernel
  simpa only [reduce,pure,SeedAutarky.Compact.step,repairable_scan,Option.elim_some] using empty

theorem repairable_run :
    (requests repairable).isEmpty = true ∧ run 0 repairable = some true := by
  constructor
  · change (Components.splitRequests (reduce repairable)).isEmpty = true
    exact (congrArg (fun f => (Components.splitRequests f).isEmpty) repairable_reduce).trans rfl
  · apply run_zero_of_empty _ repairable_reduce
    intro r hr
    simp only [repairable,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide

#print axioms repairable_old_stage
#print axioms repairable_reduce
#print axioms repairable_run

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.CompactAutarkyPreprocess.Controls
