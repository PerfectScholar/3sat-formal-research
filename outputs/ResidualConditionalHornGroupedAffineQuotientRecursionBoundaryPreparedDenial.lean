import ResidualConditionalHornGroupedAffineQuotientRecursionBoundaryQuartetParityNative
import ResidualSeedAutarkyCompactBoundaryTablesPreparedDenialNative

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPreparedDenial

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM
open SeedAutarky.Compact.BoundaryProjection.Tables

private theorem safe : Sound PreparedDenial.sat :=
  fun {_ _} => PreparedDenial.sat_exact

def run : Nat → Rows → Option Bool := BoundaryQuartetParity.runUsing PreparedDenial.sat

def solve : Rows → Bool := BoundaryQuartetParity.solveUsing PreparedDenial.sat

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT := BoundaryQuartetParity.runUsing_exact safe hit

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT :=
  BoundaryQuartetParity.solveUsing_exact safe f

theorem run_poly (n : Nat) : ComputableInPolyTime (run n) encCNF (encOption encBool) :=
  BoundaryQuartetParity.runUsing_poly PreparedDenial.sat_poly n

#print axioms run_exact
#print axioms solve_exact
#print axioms run_poly

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.BoundaryPreparedDenial
