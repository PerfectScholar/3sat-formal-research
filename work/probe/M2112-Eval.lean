import ResidualSeedAutarkyCompactBoundaryReplayControls
import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryReplayControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Replay.Controls
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryReplayPreprocess (requests run)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryReplayPreprocess.Controls (sourceFixture)

/-- info: (some (3, [2], false), some (3, [2], true)) -/
#guard_msgs in
#eval
  let check (b : Bool) := (compile (contrast b,[0,1,2])).map fun r =>
    (r.1.length,r.2.1.2.map (fun p => p.2.length),reach r 10)
  (check false,check true)

/-- info: (some (3, false), some (3, true)) -/
#guard_msgs in
#eval
  let check (b : Bool) := (attempt (discovered b)).map fun r => (r.1.length,reach r 10)
  (check false,check true)

def mixed : CNF Nat := discovered true ++
  [[(0,false),(40,false),(41,true)],[(42,false),(43,false),(44,true)],[(41,false),(42,true)]]

/-- info: some (3, [2, 2, 2, 2], 5, true, true) -/
#guard_msgs in
#eval (attempt mixed).map fun r => (r.1.length,r.2.1.2.map (fun p => p.2.length),r.2.2.length,reach r 10,reach r 41)

/-- info: (0, some true) -/
#guard_msgs in
#eval ((requests sourceFixture).length,run 0 sourceFixture)
