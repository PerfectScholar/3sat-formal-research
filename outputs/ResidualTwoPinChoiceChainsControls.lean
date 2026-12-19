import ResidualTwoPinChoiceChainsNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000

private def rename (n : Nat) : Nat := 13 * Equiv.swap (0 : Nat) 17 n + 101

private def mixed : Sources := (sourceControl false,sourceControl true,sourceControl false)

private def scrambled : CNF Nat := ((Copies.compile mixed).relabel rename).reverse

private def counts (p : Sources) : (Nat × Nat × Nat) × (Nat × Nat × Nat) :=
  ((p.1.length,p.2.1.length,p.2.2.length),
    (p.1.distinctVars.length,p.2.1.distinctVars.length,p.2.2.distinctVars.length))

theorem renamed_mixed_shrinks_each_active_formula :
    (discover scrambled).map (fun d => (counts (subproblems d),counts (projected d))) =
      some (((26,26,26),(21,21,21)),((8,8,8),(3,3,3))) := by
  decide +kernel

theorem solves_renamed_mixed_after_projection : solve scrambled = some true := by
  decide +kernel

private def reusedTail : List Packet :=
  [((2,4),(10,false),(11,true),(12,false)),((3,4),(13,true),(14,false),(15,true))]

theorem shared_tail_refuses_projection :
    recover ((0,1),rebuild (0,1) reusedTail) = none := by
  decide +kernel

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains
