import ResidualBinaryBankDemandRadiusFunctional
import ResidualPhaseChoiceTernaryDenialFactoredClosureNative

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialFactoredClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ProjectionWidth

def probe := Functional.probeUsing ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.run

theorem probe_exact {job : Job} {b : Bool} (done : probe job = some b) :
    b = true ↔ ∃ a,job.1.Holds a ∧ job.2.eval a = true :=
  Functional.probe_using_exact (solve := ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.run) ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.run_exact done

theorem probe_poly : ComputableInPolyTime probe (encPair XORSAT.encoding encCNF) (encOption encBool) :=
  Functional.probeUsing_poly (solve := ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.run) ChoicePair.TernaryDenial.JointClosure.Absorption.Factored.run_poly

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Affine.Exchange.DemandRadius.TernaryDenialFactoredClosure
