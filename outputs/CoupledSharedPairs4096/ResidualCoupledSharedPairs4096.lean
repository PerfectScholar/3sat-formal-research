import ResidualCoupledRootedTrie3072
import ResidualCoupledSharedPairs4096Part000
import ResidualCoupledSharedPairs4096Part001
import ResidualCoupledSharedPairs4096Part002
import ResidualCoupledSharedPairs4096Part003
import ResidualCoupledSharedPairs4096Part004
import ResidualCoupledSharedPairs4096Part005
import ResidualCoupledSharedPairs4096Part006
import ResidualCoupledSharedPairs4096Part007

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared

set_option maxRecDepth 65536

theorem first_rows_from_source (a : Nat → Bool) (model : (SupportSynthesis.coupledChecker 5).eval a = true) :
    ∀ j < 20027, KernelRup.Holds a (original j) := by
  exact TrieRup.checked_extension (CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.first_rows_from_source a model)
    (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans Part000.advances Part001.advances) (PivotRup.advances_trans Part002.advances Part003.advances)) (PivotRup.advances_trans (PivotRup.advances_trans Part004.advances Part005.advances) (PivotRup.advances_trans Part006.advances Part007.advances)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie4096.Shared.first_rows_from_source
