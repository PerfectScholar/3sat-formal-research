import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryParityChain
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryTablesNative
import ResidualSeedAutarkyCompactBoundaryTablesParityChainNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryParityChain

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SeedAutarky.Compact.BoundaryProjection.Tables

set_option maxRecDepth 21000
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime ParityChain.sat Components.splitStage

theorem stage_poly {ask : Rows → Option Bool} (poly : ComputableInPolyTime ask encCNF (encOption encBool)) :
    ComputableInPolyTime (stage ask) encCNF (encOption encBool) := by
  let old := (Components.splitStage_poly poly).comp BoundaryTablesPreprocess.reduce_poly
  let result := optionElimWithInput (body := fun (_ : Rows) b => some b)
    ParityChain.sat_poly old ((optionSome encBool).comp (snd encCNF encBool))
  have ready := (computableInPolyTime_all_length_le 3).ite result (const none)
  refine ready.of_enc_eq ?_
  intro f
  unfold stage
  dsimp only [Function.comp_apply]
  split
  · cases ParityChain.sat f <;> rfl
  · rfl

attribute [local irreducible] stage in
theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) := by
  induction n with
  | zero => exact stage_poly (const none)
  | succ n ih => exact stage_poly ih

#print axioms stage_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryParityChain
