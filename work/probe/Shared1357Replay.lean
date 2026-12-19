import ResidualMonotoneSelectorSharedNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

private def pairBank : Instance :=
  ([[0,1],[2,3]], [((0,1),((30,31),(10,true),(11,false),(12,true))),
    ((2,3),((32,33),(10,true),(13,true),(14,true)))])

private def coupled : Query := (pairBank,[(10,false),(31,false),(33,false)])
private def separated : Query := (pairBank,[(20,false),(31,false),(33,false)])
private def conflicting : Query := (pairBank,[(20,false),(20,true),(31,false),(33,false)])

#eval [coupled,separated,conflicting].map fun q =>
  let p := makePlan q
  let closed := closeCore p.1
  (p.1.length,p.2.1.length,p.2.2.length,(differences p).length,rootReply closed,run q)

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def forceMain : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip =>
  (runCNF (sample flip,[]),runCNF (sample flip,forceMain))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared
