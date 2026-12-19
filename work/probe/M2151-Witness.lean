import ResidualAffineDenialOrbitProjectionFeedbackControls

namespace CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls

open Cslib.Logic.PL

private def trace (p : Feedback.Input) : Nat × Bool × Bool :=
  let selected : List Scope := [(0,3),(1,3),(2,5)]
  let rows : CNF Nat := selected.flatMap (Projection.batch p)
  let code : Program := program p
  let todo : List Job := initial code rows
  (rows.length,Projection.dead rows,PairClosure.refutes (enriched code todo))

set_option maxHeartbeats 1700000 in
/-- info: (6, false, true) -/
#guard_msgs in
#eval trace input

end CanonicalResidual.PhaseJoin.AffineDenialOrbit.Cells.AffineComplement.PairClosure.Projection.FeedbackLoop.Controls
