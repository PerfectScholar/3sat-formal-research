import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientBoard
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierLayerCutBinaryTrimRelPivotProjectedSignedQuotientFixture

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Board

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open BoardBasis.OrderEffect (grouped alternating ordered raw)

set_option maxHeartbeats 1150000
set_option maxRecDepth 4096

theorem normalized_poly : ComputableInPolyTime normalized UnitGround.encState encCNF := by
  have both : ComputableInPolyTime (fun s : State => (buildPlan s,s.1)) UnitGround.encState
      (encPair (encList (encPair encNat (encPair encNat encBool))) encCNF) :=
    buildPlan_poly.prod (fst encCNF SignedSharing.encForm)
  exact (contract_poly.comp both).of_enc_eq (fun _ => rfl)

def basis (s : State) : CNF Nat := BinaryBasis.reduce (normalized s)

theorem basis_poly : ComputableInPolyTime basis UnitGround.encState encCNF :=
  BinaryBasis.reduce_poly.comp normalized_poly

theorem ordered_inputs_clear :
    normalized (ordered grouped,raw) = [] ∧ normalized (ordered alternating,raw) = [] := by decide +kernel

theorem complementary_frame_clears : normalized Fixture.rejected = [] := by decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.LayerCut.BinaryTrim.RelPivot.Projected.SignedQuotient.Board
