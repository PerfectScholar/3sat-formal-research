import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorCapacityUpgrade
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorObservationCacheExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityUpgrade

open ObservationCache (unitQuery priorObservations observed_cache pinLow)

set_option maxHeartbeats 1200000

theorem upgrade_one_new_call :
    newCalls priorObservations (PatternGuard.schedule 1 [] [2]) = 1 := by
  rw [observed_cache]
  decide

theorem eliminated_needs_no_call :
    newCalls priorObservations (PatternGuard.schedule 1 pinLow [2]) = 0 := by
  rw [observed_cache]
  decide

theorem repaired_summary :
    ScheduleFeedback.recover [2] (upgrade 1 unitQuery [2] priorObservations
      (PatternGuard.schedule 1 [] [2])) = some [[(2,true)]] := by
  rw [observed_cache]
  decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.CapacityUpgrade
