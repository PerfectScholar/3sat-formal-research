import ModThreeResidueDenseNative

namespace CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode.Replay

open ResidueLayout (pivots scan)
open ResidueLayout.Selection (select)
open Peel (Accepts)

set_option maxHeartbeats 8500000
set_option maxRecDepth 23500

def single : ResidueReadouts.Input := ([[1,1],[1,1]],[((0,0),(1,0))])

theorem single_decision :
    width single = 7 ∧ (dense single).length = 6 ∧
    pivots (width single) (dense single) = [0,1,2] ∧
    select (width single) (dense single) = some [0,1,2] ∧
    ResidueLayout.Selection.solve (width single) (dense single) = some true := by
  decide +kernel

def sumNotZero : ResidueReadouts.Input := ([[1,1],[1,1]],Hard.line 0 1 0)

theorem sum_relation_reaches_unresolved_readouts :
    width sumNotZero = 10 ∧ (dense sumNotZero).length = 12 ∧
    select (width sumNotZero) (dense sumNotZero) = some [0,1,2,3,4,5] ∧
    ResidueLayout.Selection.solve (width sumNotZero) (dense sumNotZero) = none := by
  decide +kernel

theorem sum_relation_is_satisfiable : Accepts (width sumNotZero) (dense sumNotZero) := by
  refine ⟨fun i => i == 6 || i == 1 || i == 3 || i == 5,?_⟩
  decide +kernel

end CanonicalResidual.ModThreeDense.PairMasks.ResidueReadouts.DenseCode.Replay
