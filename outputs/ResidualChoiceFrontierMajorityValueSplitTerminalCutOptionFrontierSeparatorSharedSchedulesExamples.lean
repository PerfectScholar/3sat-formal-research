import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorSharedSchedulesNative
import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorGuardedContextExamples

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules

set_option maxHeartbeats 2200000
set_option maxRecDepth 2500

def paired (same : Bool) : Query :=
  ((GroundContext.interiorQuery true).1 ++ [(2,9,9),(9,3,if same then 4 else 5)],(0,1))

def pairedJobs (same : Bool) : List Job :=
  let q := paired same
  jobs (Shared.layout q (boundaryNames q [2,3,4,5]))

theorem same_requests : requested (pairedJobs true) = [[2,3,4],[2,3,4]] := by decide

theorem overlap_requests : requested (pairedJobs false) = [[2,3,4],[2,3,5]] := by decide

theorem same_checks : checkCount (requested (pairedJobs true)) = 16 ∧
    checkCount (keys (pairedJobs true)) = 8 := by
  rw [show keys (pairedJobs true) = (requested (pairedJobs true)).dedup from rfl,same_requests]
  decide

theorem overlap_checks : checkCount (requested (pairedJobs false)) = 16 ∧
    checkCount (keys (pairedJobs false)) = 16 := by
  rw [show keys (pairedJobs false) = (requested (pairedJobs false)).dedup from rfl,overlap_requests]
  decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.SharedSchedules
