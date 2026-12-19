import ResidualCoupledRootedTrie
import ResidualCoupledRootedTrie3072Part000
import ResidualCoupledRootedTrie3072Part001
import ResidualCoupledRootedTrie3072Part002
import ResidualCoupledRootedTrie3072Part003
import ResidualCoupledRootedTrie3072Part004
import ResidualCoupledRootedTrie3072Part005
import ResidualCoupledRootedTrie3072Part006
import ResidualCoupledRootedTrie3072Part007

namespace CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072

set_option maxRecDepth 65536

theorem first_rows_from_source (a : Nat → Bool) (model : (SupportSynthesis.coupledChecker 5).eval a = true) :
    ∀ j < 19003, KernelRup.Holds a (original j) := by
  exact TrieRup.checked_extension (CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie.first_rows_from_source a model)
    (PivotRup.advances_trans (PivotRup.advances_trans (PivotRup.advances_trans Part000.advances Part001.advances) (PivotRup.advances_trans Part002.advances Part003.advances)) (PivotRup.advances_trans (PivotRup.advances_trans Part004.advances Part005.advances) (PivotRup.advances_trans Part006.advances Part007.advances)))

end CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072

#print axioms CanonicalResidual.WideAuxiliary.JointBoundary.MonotoneSynthesis.CoupledRootedTrie3072.first_rows_from_source
