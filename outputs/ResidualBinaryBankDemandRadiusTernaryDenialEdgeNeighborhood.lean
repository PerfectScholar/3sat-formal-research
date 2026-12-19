import ResidualPhaseChoiceHellyEdgeNeighborhoodNative
import ResidualBinaryBankDemandRadiusTernaryDenialNeighborhood

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialEdgeNeighborhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored
open ChoiceHelly.Critical.ShortTail

def simplify (s : ChoicePair.State) : Option Bool :=
  (EdgeNeighborhood.finish s).orElse fun _ => TernaryDenialNeighborhood.simplify s

def run := ShortTailEntry.runWith simplify

def probe := Functional.probeUsing run

set_option maxHeartbeats 2200000

attribute [local irreducible] EdgeNeighborhood.finish TernaryDenialNeighborhood.simplify in
theorem simplify_exact {s : ChoicePair.State} (unique : ChoicePair.Unique s) {b : Bool}
    (hit : simplify s = some b) : b = true ↔ ¬ ChoicePair.Model s := by
  cases first : EdgeNeighborhood.finish s with
  | none =>
    exact TernaryDenialNeighborhood.simplify_exact unique (by
      simpa only [simplify,first,Option.orElse_none] using hit)
  | some bit =>
    have eq : bit = b := by simpa only [simplify,first,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ EdgeNeighborhood.finish_exact unique first

private abbrev S := encPair (encList (encPair BatchBinary.encRow encUnary))
  (encList (encPair (encPair encUnary BatchBinary.encLit) (encPair encUnary BatchBinary.encLit)))

attribute [local irreducible] ComputableInPolyTime

theorem simplify_poly : ComputableInPolyTime simplify S (encOption encBool) :=
  AnchoredEntry.or_else_poly EdgeNeighborhood.finish_poly TernaryDenialNeighborhood.simplify_poly

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run) (ShortTailEntry.run_with_exact simplify_exact) done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run) (ShortTailEntry.run_with_poly simplify_poly)

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialEdgeNeighborhood
