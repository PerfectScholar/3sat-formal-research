import ResidualConditionalHornGroupedAffineQuotientRecursionPreprocessor
import ResidualPureSweepVariableFuel

namespace CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PureSweep (normalize normalize_sublist normalize_sat)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.SignedCoverStream.Gram.Difference.Alternation.Guarded.Boundary.Cover.Raw.Discovery.Partial.Syndrome (parts)

set_option maxRecDepth 19500
set_option maxHeartbeats 4800000

def preprocessor : Preprocessor :=
  ⟨PureSweep.normalize,normalize_sublist,normalize_sat⟩

theorem normalize_width {f : Rows} (width : WidthThree f) : WidthThree (PureSweep.normalize f) :=
  preprocessor.reduce_width width

theorem normalize_rank (f : Rows) : rank (PureSweep.normalize f) ≤ rank f :=
  preprocessor.reduce_rank f

def stage (ask : Rows → Option Bool) (f : Rows) : Option Bool := preprocessor.stage ask f

theorem stage_sound {ask : Rows → Option Bool} (safe : Sound ask) : Sound (stage ask) :=
  preprocessor.stage_sound safe

theorem stage_exact {ask : Rows → Option Bool} (safe : Sound ask) {f : Rows} {b : Bool}
    (hit : stage ask f = some b) : b = true ↔ f ∈ ThreeSAT :=
  preprocessor.stage_exact safe hit

def run (n : Nat) : Rows → Option Bool := preprocessor.run n

theorem run_sound (n : Nat) : Sound (run n) := preprocessor.run_sound n

theorem run_exact {n : Nat} {f : Rows} {b : Bool} (hit : run n f = some b) :
    b = true ↔ f ∈ ThreeSAT :=
  preprocessor.run_exact hit

theorem run_total_by_parts {n : Nat} {f : Rows} (width : WidthThree f)
    (bound : ∀ g ∈ parts (PureSweep.normalize f), rank g ≤ n) : (run n f).isSome = true :=
  preprocessor.run_total_by_parts width bound

theorem run_total {n : Nat} {f : Rows} (width : WidthThree f) (bound : rank f ≤ n) :
    (run n f).isSome = true :=
  preprocessor.run_total width bound

def requests (f : Rows) : List Rows := Components.splitRequests (PureSweep.normalize f)

theorem request_count {f : Rows} (width : WidthThree f) : (requests f).length ≤ rank f :=
  preprocessor.request_count width

theorem stage_agrees {ask other : Rows → Option Bool} {f : Rows}
    (onRequests : ∀ g ∈ requests f, ask g = other g) : stage ask f = stage other f :=
  preprocessor.stage_agrees onRequests

def solve (f : Rows) : Bool := preprocessor.solve f

theorem solve_exact (f : Rows) : solve f = true ↔ f ∈ ThreeSAT :=
  preprocessor.solve_exact f

theorem solve_eq (f : Rows) : solve f = Components.solve f :=
  Bool.eq_iff_iff.mpr ((solve_exact f).trans (Components.solve_exact f).symm)

#print axioms normalize_rank
#print axioms stage_exact
#print axioms run_total_by_parts
#print axioms run_total
#print axioms request_count
#print axioms stage_agrees
#print axioms solve_exact
#print axioms solve_eq

end CanonicalResidual.ConditionalHornPairs.Regional.PairPorts.Feedback.Factored.FusionClosure.Grouped.AffineCheck.Quotient.ExactCofactor.Residual.HeadCover.Recursion.Shared.Components.PurePreprocess
