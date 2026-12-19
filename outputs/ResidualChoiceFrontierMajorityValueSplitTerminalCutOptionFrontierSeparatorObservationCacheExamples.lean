import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorObservationCache

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ObservationCache

open ScheduleFeedback (observe recover)
open Cslib.Logic.PL

set_option maxHeartbeats 1700000

def unitQuery : Query := ([(2,0,0)],(0,1))

def priorObservations : List ScheduleFeedback.Observation := observe 1 0 unitQuery [] [2]

def pinLow : CNF Nat := [[(2,false)]]

def pinHigh : CNF Nat := [[(2,true)]]

theorem observed_cache : priorObservations = [([false],true,some false),([true],true,none)] := by decide

theorem prior_unknown : recover [2] priorObservations = none := by
  rw [observed_cache]
  decide

theorem eliminated_unknown : recover [2] (overlay priorObservations (PatternGuard.schedule 1 pinLow [2])) =
    some [[(2,true)]] := by
  rw [observed_cache]
  decide

theorem retained_unknown : recover [2] (overlay priorObservations (PatternGuard.schedule 1 pinHigh [2])) =
    none := by
  rw [observed_cache]
  decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ObservationCache
