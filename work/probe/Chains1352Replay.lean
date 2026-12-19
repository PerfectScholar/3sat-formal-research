import ResidualTwoPinChoiceChainsDecode
import ResidualOppositeBinarySettleBasisControls

open Cslib.Logic.PL
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains (projected)
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

def replay1352 : CNF Nat :=
  ((CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.compile (sourceControl false,sourceControl true,sourceControl false)).relabel
    (fun n => 13 * Equiv.swap (0 : Nat) 17 n + 101)).reverse

def report1352 (p : Sources) :=
  ((p.1.length,p.2.1.length,p.2.2.length),
    (p.1.distinctVars.length,p.2.1.distinctVars.length,p.2.2.distinctVars.length))

#eval (discover replay1352).map fun d => (report1352 (subproblems d),report1352 (projected d))
#eval CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.solve replay1352
