import ResidualCoupledRootedTriePart000
import ResidualCoupledRootedTriePart001
import ResidualCoupledRootedTriePart002
import ResidualCoupledRootedTriePart003
import ResidualCoupledRootedTriePart004
import ResidualCoupledRootedTriePart005
import ResidualCoupledRootedTriePart006
import ResidualCoupledRootedTriePart007
import ResidualCoupledRootedTriePart008
import ResidualCoupledRootedTriePart009
import ResidualCoupledRootedTriePart010
import ResidualCoupledRootedTriePart011
import ResidualCoupledRootedTriePart012
import ResidualCoupledRootedTriePart013
import ResidualCoupledRootedTriePart014
import ResidualCoupledRootedTriePart015

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie

set_option maxRecDepth 65536

theorem first_rows_from_source (a : Nat → Bool) (model : (SupportSynthesis.coupledChecker 5).eval a = true) :
    ∀ j < 17979, KernelRup.Holds a (original j) := by
  have input (j : Nat) (early : j < 15931) : KernelRup.Holds a (original j) := by
    have arch : j < first := early
    rw [original, ite_eq_left arch]
    exact CoupledArchive.modeled_rowAt model early
  exact (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans Part000.advances Part001.advances) (PivotRup.advances_trans Part002.advances Part003.advances)) (PivotRup.advances_trans (PivotRup.advances_trans Part004.advances Part005.advances) (PivotRup.advances_trans Part006.advances Part007.advances))) (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans Part008.advances Part009.advances) (PivotRup.advances_trans Part010.advances Part011.advances)) (PivotRup.advances_trans (PivotRup.advances_trans Part012.advances Part013.advances) (PivotRup.advances_trans Part014.advances Part015.advances)))) a input

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.first_rows_from_source
