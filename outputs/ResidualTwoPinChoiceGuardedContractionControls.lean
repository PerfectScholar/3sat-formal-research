import ResidualTwoPinChoiceGuardedContractionNative

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private def sourceTest : Sources := ([[(10,true),(11,true),(12,true)]],[],[])

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample : CNF Nat := ((Copies.compile sourceTest).relabel rename).reverse

private def name (s : Slot) : Nat := rename (visit (0,s))

private def offHead : Pins := [(name .left,true),(name .right,true),(name (.head 0),false)]

private def forcedTail : Pins :=
  [(name (.tail 0),true),(name (.orig 11),false),(name (.orig 12),false)]

theorem renamed_unpinned_removes_two_names :
    (sample.length,sample.distinctVars.length,(prepare (sample,[])).map
      (fun g => (g.length,g.distinctVars.length))) = (11,11,some (9,9)) := by
  decide +kernel

theorem renamed_head_pin_kept_before_branch_search :
    (prepare (sample,offHead)).map
      (fun g => g.contains [(name .right,false),(name .left,false)] ||
        g.contains [(name .left,false),(name .right,false)]) = some true := by
  decide +kernel

theorem renamed_tail_emits_binary_constraint :
    (prepare (sample,forcedTail)).map
      (fun g => g.contains [(name (.orig 11),true),(name (.orig 12),true)]) = some true := by
  decide +kernel

theorem shared_tail_fails_clean :
    clean [] [((0,1),((2,4),(10,false),(11,true),(12,false))),
      ((0,1),((3,4),(13,true),(14,false),(15,true)))] = false := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction
