import ResidualTwoPinChoiceRecoveryNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

private theorem source_shape (b : Bool) : (sourceControl b).IsExactThreeDistinct := by
  cases b <;> decide +kernel

theorem recovered_pair_after_reordering (b : Bool) :
    unwrap (encoded (sourceControl b)).reverse = some (sourceControl b) :=
  unwrap_reaches_permutation (source_shape b) (List.reverse_perm _)

theorem recovered_pair_size (b : Bool) :
    (encoded (sourceControl b)).length = 80 ∧ (sourceControl b).length = 8 := by
  rw [← assemble_eq,assembly_size]
  cases b <;> decide +kernel

theorem missing_activation_row_refused : unwrap ((encoded []).drop 1) = none := by
  decide +kernel

theorem reversed_literal_order_control :
    unwrap ((encoded [[(0,true),(1,false),(2,true)]]).map List.reverse) =
      some [[(0,true),(2,true),(1,false)]] := by
  decide +kernel

theorem recovered_decision_pair (b : Bool) :
    decideRecovered (encoded (sourceControl b)).reverse = some b := by
  unfold decideRecovered
  rw [recovered_pair_after_reordering,Option.bind_some]
  cases b <;> decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Recovery
