import ResidualSignedChoiceHallCoverageAnchorSharedNative

/-! Replay the shared cross-parent pass at the original signed-covering entry. -/
namespace CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases

def crossingQuery (last : Bool) : SignQuery :=
  (List.range 10,List.range 10,
    [([0,4,8,9],[1,5,6,7]),([1,4],[0,5]),([2,5,8,9],[2,4,6,7]),
     (if last then [3,7] else [3,7,9],if last then [3,6,8,9] else [3,6,8])])

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem crossing_query_compared :
    PureCleanup.attempt (crossingQuery true) = none ∧
    PureCleanup.attempt (crossingQuery false) = none ∧
    attempt (crossingQuery true) = some true ∧
    attempt (crossingQuery false) = some false := by
  decide +kernel

end CanonicalResidual.SignedChoice.HallCuts.RowComponents.Quotient.CoverageAnchors.SharedPhases
