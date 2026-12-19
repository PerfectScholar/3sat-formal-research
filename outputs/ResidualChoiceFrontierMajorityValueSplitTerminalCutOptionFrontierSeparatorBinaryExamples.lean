import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierSeparatorBinaryCoverage

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary

set_option maxHeartbeats 2200000
set_option maxRecDepth 2800

def overlappingPairs : Query :=
  ([(2,3,20),(3,4,21),(4,5,22),(5,6,23),(6,7,24)],(0,1))

def pairBoundary : List Nat := [2,3,4,5,6,7]

theorem overlappingPairs_layout :
    (boundaryNames overlappingPairs pairBoundary).length = 6 ∧
    ((LocalScope.pieces (Shared.layout overlappingPairs pairBoundary)).map
      (LocalScope.scope pairBoundary)) = [[],[2,3],[3,4],[4,5],[5,6],[6,7]] := by decide

theorem overlappingPairs_shared_skips :
    Shared.solve 2 2 overlappingPairs pairBoundary = none := by decide

theorem overlappingPairs_binary_decides :
    solve 2 overlappingPairs pairBoundary = some true := by decide

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Separator.Binary
