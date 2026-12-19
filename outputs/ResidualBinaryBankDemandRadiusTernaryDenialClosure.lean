import ResidualBinaryBankDemandRadiusFunctional
import ResidualPhaseChoiceTernaryDenialClosureNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth

def probe := Functional.probeUsing ChoicePair.TernaryDenial.Closure.run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := ChoicePair.TernaryDenial.Closure.run) ChoicePair.TernaryDenial.Closure.run_exact done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := ChoicePair.TernaryDenial.Closure.run) ChoicePair.TernaryDenial.Closure.run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialClosure
