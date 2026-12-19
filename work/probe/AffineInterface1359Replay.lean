import ResidualMonotoneSelectorAffineInterfaceNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)
open CanonicalResidual.PhaseJoin

private def p : Plan :=
  ([],([((0,1),[(10,true)]),((2,3),[(11,true)])],[[(0,1)]]))

private def bridge (v : Nat) : Closed :=
  ([⟨[10,11,12],false⟩,⟨[v],false⟩], [[(12,false)]])

#eval [13,11].map fun v =>
  let c := bridge v
  let observed := observe p c
  let region := reachable observed (deltaSeeds p)
  let other := (splitCore p observed).2
  (c.1.length,observed.1.length,region,other.2.length,solveClosed p c)

#eval let c := bridge 11
  Boundary.solveSplit p (splitCore p (trim c c.2.vars))

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def pins : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip => (runCNF (sample flip,[]),runCNF (sample flip,pins))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface
