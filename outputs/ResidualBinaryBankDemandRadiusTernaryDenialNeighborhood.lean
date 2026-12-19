import ResidualPhaseChoiceHellyNeighborhoodNative
import ResidualBinaryBankDemandRadiusTernaryDenialMaximalSupports

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialNeighborhood

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored
open ChoiceHelly.Critical.ShortTail

def simplify (s : ChoicePair.State) : Option Bool :=
  (Neighborhood.finish s).orElse fun _ => ChoiceHelly.Critical.ShortTail.MaximalSupports.finish s

def run := ShortTailEntry.runWith simplify

def probe := Functional.probeUsing run

set_option maxHeartbeats 2000000

attribute [local irreducible] Neighborhood.finish ChoiceHelly.Critical.ShortTail.MaximalSupports.finish in
theorem simplify_exact {s : ChoicePair.State} (unique : ChoicePair.Unique s) {b : Bool}
    (hit : simplify s = some b) : b = true ↔ ¬ ChoicePair.Model s := by
  cases first : Neighborhood.finish s with
  | none =>
    exact ChoiceHelly.Critical.ShortTail.MaximalSupports.finish_exact unique (by
      simpa only [simplify,first,Option.orElse_none] using hit)
  | some bit =>
    have eq : bit = b := by simpa only [simplify,first,Option.orElse_some,Option.some.injEq] using hit
    exact eq ▸ Neighborhood.finish_exact unique first

private abbrev S := encPair (encList (encPair BatchBinary.encRow encUnary))
  (encList (encPair (encPair encUnary BatchBinary.encLit) (encPair encUnary BatchBinary.encLit)))

attribute [local irreducible] ComputableInPolyTime

theorem simplify_poly : ComputableInPolyTime simplify S (encOption encBool) :=
  AnchoredEntry.or_else_poly Neighborhood.finish_poly ChoiceHelly.Critical.ShortTail.MaximalSupports.finish_poly

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run) (ShortTailEntry.run_with_exact simplify_exact) done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run) (ShortTailEntry.run_with_poly simplify_poly)

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialNeighborhood
