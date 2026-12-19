import ResidualMonotoneSelectorEntry
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

private def manyTerms : Instance :=
  ([[0,1,4],[0,1,2,3],[0,1,5],[2,3,6],[0,1,7],[2,3,8]],
    [((0,1),((30,31),(10,true),(11,false),(12,true))),
      ((2,3),((32,33),(13,false),(14,true),(15,true)))])

private def denied : Pins := [(10,false),(11,true),(12,false),(13,true),(14,false),(15,false)]

#eval (run (manyTerms,[]),run (manyTerms,denied),run (manyTerms,[(32,true)]))

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def encodedTest (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def activeMain : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip =>
  let g := encodedTest flip
  (runCNF (g,[]),runCNF (g,activeMain),((fromCNF g).map fun p => (jobs (p,activeMain)).map List.length))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone
