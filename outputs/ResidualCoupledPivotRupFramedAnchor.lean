import ResidualCoupledPivotRupFramedAlignment

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix

open SupportSynthesis (coupledChecker)
open PivotRup

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem first_rows_from_source (a : Nat → Bool) (model : (coupledChecker 5).eval a = true) :
    ∀ i (bound : i < derivedRows.size), KernelRup.Holds a derivedRows[i] := by
  have known (j : Nat) (early : j < first) : KernelRup.Holds a (original j) := by
    rw [original, ite_eq_left early]
    exact CoupledArchive.modeled_rowAt model (show j < 15931 from early)
  intro i bound
  have count : steps.length = derivedRows.size := by decide +kernel
  have below : first + i < first + steps.length := by rw [count]; omega
  have result := checked_alignment a known (first + i) below
  have derived : ¬ first + i < first := by omega
  simpa only [original, ite_eq_right derived, Nat.add_sub_cancel_left, Array.getElem?_eq_getElem bound,
    Option.getD_some] using result

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledPivotRupFramedPrefix.first_rows_from_source
