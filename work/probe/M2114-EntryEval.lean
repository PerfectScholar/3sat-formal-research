import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryPolarity
import ResidualSeedAutarkyCompactBoundaryTablesPolarityControls

open Cslib.Logic.PL
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Controls (cycle)
open CanonicalResidual.SeedAutarky.Compact.BoundaryProjection.Tables.Polarity.Controls (inconsistentCycle)
open CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPolarity (run)

def malformed : CNF Nat := [[(0,true),(1,true),(2,true),(3,true)]]

/-- info: (some true, some false, none) -/
#guard_msgs in
#eval (run 0 (cycle 5),run 0 inconsistentCycle,run 0 malformed)
