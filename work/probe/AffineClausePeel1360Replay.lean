import ResidualMonotoneSelectorAffineClausePeelControls
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

#eval [true,false].map fun phase =>
  let c := phaseCore phase
  let result := prepare phasePlan c
  ((c.1.length,c.2.length),(result.1.length,result.2.length),
    reachable result (deltaSeeds phasePlan),solveClosed phasePlan c)

#eval (solveClosed observedPivot (phaseCore true),solveClosed phasePlan ((phaseCore false).1,[endRow]))

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def pins : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip => (runCNF (sample flip,[]),runCNF (sample flip,pins))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel

