import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorScheduleFeedbackNative

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback

open Cslib.Logic.PL

set_option maxHeartbeats 4300000
set_option maxRecDepth 3600

def learningQuery (helpful : Bool) : Query :=
  ([(0,2,7),(7,3,if helpful then 1 else 0),(7,7,4)],(0,1))

def seedUnits : CNF Nat := [[(0,true)],[(1,false)]]

def learned (helpful : Bool) : CNF Nat := (step 3 8 (learningQuery helpful) seedUnits [2,3,4]).1

def nextScope : List Nat := [2,3,5]

theorem example_scope (helpful : Bool) :
    LocalScope.scope [2,3,4,5] (learningQuery helpful).1 = [2,3,4] := by
  cases helpful <;> decide

theorem helpful_learns_edge : [(2,true),(3,true)] ∈ learned true := by decide

theorem inert_lacks_edge : [(2,true),(3,true)] ∉ learned false := by decide

theorem initial_calls : PatternGuard.callCount (PatternGuard.schedule 3 seedUnits nextScope) = 8 := by decide

theorem helpful_next_calls : PatternGuard.callCount (PatternGuard.schedule 3 (learned true) nextScope) = 6 := by decide

theorem inert_next_calls : PatternGuard.callCount (PatternGuard.schedule 3 (learned false) nextScope) = 8 := by decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.ScheduleFeedback
