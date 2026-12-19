import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGuardedContextNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorInteriorContextExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext

open GroundContext (interiorQuery)

set_option maxHeartbeats 3200000
set_option maxRecDepth 3000

def sampleLayout (restrict : Bool) : Shared.Layout :=
  Shared.layout (interiorQuery restrict) (boundaryNames (interiorQuery restrict) GroundContext.boundary)

def scheduledCalls (restrict : Bool) : Option (List Nat) :=
  let d := sampleLayout restrict
  (seed 4 d).map fun base => (wideBodies d).map fun f =>
    PatternGuard.callCount (PatternGuard.schedule 3 base (LocalScope.scope d.2.1 f))

theorem unfiltered_calls (restrict : Bool) :
    ((wideBodies (sampleLayout restrict)).map fun f =>
      (casesAt 3 (LocalScope.scope (sampleLayout restrict).2.1 f)).length) = [8] := by
  cases restrict <;> decide

theorem helpful_calls : scheduledCalls true = some [6] := by decide

theorem inert_calls : scheduledCalls false = some [8] := by decide

theorem guarded_decides_helpful : solve 4 (interiorQuery true) GroundContext.boundary = some true := by decide

theorem guarded_skips_inert : solve 4 (interiorQuery false) GroundContext.boundary = none := by decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.GuardedContext
