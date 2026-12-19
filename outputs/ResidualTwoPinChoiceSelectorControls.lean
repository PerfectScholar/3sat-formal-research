import ResidualTwoPinChoiceSelectorNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private def sourceTest : Sources := ([[(10,true),(11,true),(12,true)]],[],[])

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample : CNF Nat := ((Copies.compile sourceTest).relabel rename).reverse

private def name (i : Axis) (s : Slot) : Nat := rename (visit (i,s))

private def main : Pins := [(name 0 .left,true),(name 0 .right,true)]

private def noPair : Pins := [(name 0 .left,false),(name 1 .left,false),(name 2 .left,false)]

private def read (pins : Pins) : Option (List (CNF Nat)) :=
  (prepare sample).map fun p => tasks p.1 p.2 pins

theorem forced_main_emits_only_source :
    read main = some [[[(name 0 (.orig 10),true),(name 0 (.orig 11),true),(name 0 (.orig 12),true)]]] := by
  decide +kernel

theorem identical_empty_backups_share_job :
    (read []).map List.length = some 2 := by
  decide +kernel

theorem disabled_selectors_require_no_job : read noPair = some [] := by
  decide +kernel

theorem blocked_private_head_emits_empty_clause :
    read (main ++ [(name 0 (.head 0),false)]) =
      some [[[(name 0 (.head 0),false)],[]]] := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
