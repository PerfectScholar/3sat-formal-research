import ResidualSemanticSupportSplitRetagNative
import ResidualSemanticSupportSplitFrequency

namespace CanonicalResidual.SemanticSupport.SplitRetag

open Cslib.Logic.PL Cslib.Complexity

private def hide (f : CNF Nat) : CNF Nat :=
  (((toThreeSAT f).relabel (fun v => 2*v+1000)).map List.reverse).reverse

private def wide : CNF Nat := [[(4,true),(1,false),(9,true),(2,false)]]

theorem masked_chain_control : marked (hide wide) 1002 = true ∧
    label (hide wide) 1002 = 1 ∧ safe (hide wide) = true ∧
    (SplitOrder.recover ((renamed (hide wide)).map SplitAlign.align)).isSome = true := by
  decide

private def twoVariableParity : CNF Nat := [[(10,true),(20,false)],[(10,false),(20,true)]]

theorem ambiguous_count_control : marked twoVariableParity 10 = true ∧
    marked twoVariableParity 20 = true ∧ safe twoVariableParity = false ∧
    attempt twoVariableParity = none := by
  decide

private def parityFour : CNF Nat := ParityCatalog.block [4,1,9,2] false

private def opposedFour : CNF Nat := parityFour ++ ParityCatalog.block [4,1,9,2] true

-- Replay both full pipelines in the compiled evaluator. The small controls above are kernel proofs.
set_option linter.hashCommand false in
#guard (SplitAlign.attempt (hide parityFour),attempt (hide parityFour)) == (none,some true)

set_option linter.hashCommand false in
#guard (SplitAlign.attempt (hide opposedFour),attempt (hide opposedFour)) == (none,some false)

end CanonicalResidual.SemanticSupport.SplitRetag
