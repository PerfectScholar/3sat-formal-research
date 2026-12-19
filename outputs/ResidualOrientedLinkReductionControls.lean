import ResidualOrientedLinkReduction
import ResidualAffineEmptyThreeRecovery

namespace CanonicalResidual.OrientedLinkBatch.Reduction.Controls

open Cslib.Logic.PL

set_option maxHeartbeats 3400000
set_option maxRecDepth 23000

private def contradictionInput : CNF Nat := [[(0,true)],[(0,false)]]

def shuffled : CNF Nat :=
  ((AffineEmptyThreeEncoding.Padding.build contradictionInput).relabel (128 - ·)).reverse.map List.reverse

theorem shuffled_compacts :
    shuffled.length = 24 ∧ (CompanionCollapse.collapse shuffled).length = 16 ∧
      (selected (CompanionCollapse.collapse shuffled)).length = 8 ∧
      (reduce (CompanionCollapse.collapse shuffled)).length = 8 ∧ (prepare shuffled).length = 4 := by
  decide +kernel

theorem shuffled_untagged : AffineEmptyThreeEncoding.Recovery.recover shuffled = none ∧ run shuffled = some false := by
  decide +kernel

private def conflict : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(3,true)],[(1,false),(4,true)]]

theorem shared_premise_preserved : (proposed conflict).length = 2 ∧ selected conflict = [] ∧ reduce conflict = conflict := by
  decide +kernel

end CanonicalResidual.OrientedLinkBatch.Reduction.Controls
