import ResidualTwoPinChoiceSelectorNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def name (i : Axis) (s : Slot) : Nat := rename (visit (i,s))

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def main : Pins := [(name 0 .left,true),(name 0 .right,true)]

private def blocked : Pins := [(name 0 .left,false),(name 1 .left,false),(name 2 .left,false)]

private def sizes (g : CNF Nat) (pins : Pins) : Option (List (Nat × Nat × Nat)) :=
  (prepare g).map fun p => (tasks p.1 p.2 pins).map fun f =>
    (f.length,f.distinctVars.length,(f.map List.length).foldl max 0)

#eval [false,true].map fun flip =>
  let g := sample flip
  (g.length,g.distinctVars.length,sizes g [],sizes g main,sizes g blocked)

#eval (runBatch (sample false,[[],main,blocked]),runBatch (sample true,[[],main,blocked]))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.SelectorModes
