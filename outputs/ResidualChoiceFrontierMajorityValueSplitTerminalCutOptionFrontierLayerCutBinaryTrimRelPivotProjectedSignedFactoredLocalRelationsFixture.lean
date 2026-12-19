import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedFactoredLocalRelationsExact

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.Fixture

open Cslib.Logic.PL

private def cube (opposite : Bool) : CNF Nat :=
  [[(0,false),(1,!opposite),(2,false)],[(0,false),(1,!opposite),(2,true)],
   [(0,true),(1,opposite),(2,false)],[(0,true),(1,opposite),(2,true)]]

set_option maxRecDepth 4096 in
theorem learns_both_signs (s : Bool) : board (cube s) = CommonQuotient.rows 0 1 s := by
  cases s <;> decide +kernel

theorem same_support : (cube false).map (List.map Prod.fst) =
    (cube true).map (List.map Prod.fst) := rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.FactoredPhase.Regions.DenseObstruction.AutarkyEntry.LocalRelations.Fixture

