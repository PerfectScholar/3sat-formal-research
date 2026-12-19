import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryQuartetParity
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryParityChainNative
import ResidualSeedAutarkyCompactBoundaryTablesQuartetParityNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryQuartetParity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open SeedAutarky.Compact.BoundaryProjection.Tables

set_option maxRecDepth 21000
set_option maxHeartbeats 3700000
attribute [local irreducible] ComputableInPolyTime QuartetParity.sat BoundaryParityChain.stage

theorem stageUsing_poly {direct ask : Rows → Option Bool}
    (terminal : ComputableInPolyTime direct encCNF (encOption encBool)) (poly : ComputableInPolyTime ask encCNF (encOption encBool)) :
    ComputableInPolyTime (stageUsing direct ask) encCNF (encOption encBool) := by
  let old := BoundaryParityChain.stage_poly poly
  let result := optionElimWithInput (body := fun (_ : Rows) b => some b)
    terminal old ((optionSome encBool).comp (snd encCNF encBool))
  have ready := (computableInPolyTime_all_length_le 3).ite result (const none)
  refine ready.of_enc_eq ?_
  intro f
  unfold stageUsing
  split
  · cases direct f <;> rfl
  · rfl

attribute [local irreducible] stageUsing in
theorem runUsing_poly {direct : Rows → Option Bool}
    (terminal : ComputableInPolyTime direct encCNF (encOption encBool)) (n : Nat) :
    ComputableInPolyTime (runUsing direct n) encCNF (encOption encBool) := by
  induction n with
  | zero => exact stageUsing_poly terminal (const none)
  | succ n ih => exact stageUsing_poly terminal ih

theorem stage_poly {ask : Rows → Option Bool} (poly : ComputableInPolyTime ask encCNF (encOption encBool)) :
    ComputableInPolyTime (stage ask) encCNF (encOption encBool) :=
  stageUsing_poly QuartetParity.sat_poly poly

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  runUsing_poly QuartetParity.sat_poly n

#print axioms stageUsing_poly
#print axioms runUsing_poly
#print axioms stage_poly
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryQuartetParity
