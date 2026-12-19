import ResidualMonotoneSelectorAffineCollectivePeelControls
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

#eval (safe jointContext.1 (jointContext.2,11),factored jointContext.1 (jointContext.2,11),
  jointContext.2.length,(prepare phasePlan jointContext).2.length,solveClosed phasePlan jointContext)

#eval [1,4,8].map fun n =>
  let p := (fullChain n,0)
  let hole := (splitChain n n,0)
  (n,(sides p).1.length,factored [] p,factored [] hole)

#eval (solveClosed (endPlan 4) ([],splitChain 4 3),
  solveClosed (endPlan 4) ([],BoundedPivot.outsideRows (splitChain 4 3,0)))

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def pins : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip => (runCNF (sample flip,[]),runCNF (sample flip,pins))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

