import ResidualPhaseChoiceHellyMaximalSupportsNative
import ResidualBinaryBankDemandRadiusTernaryDenialShortTail

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialMaximalSupports

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth
open ChoicePair.TernaryDenial.JointClosure.Absorption.Factored

def run := ShortTailEntry.runWith ChoiceHelly.Critical.ShortTail.MaximalSupports.finish

def probe := Functional.probeUsing run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := run)
    (ShortTailEntry.run_with_exact ChoiceHelly.Critical.ShortTail.MaximalSupports.finish_exact) done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := run)
    (ShortTailEntry.run_with_poly ChoiceHelly.Critical.ShortTail.MaximalSupports.finish_poly)

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialMaximalSupports
