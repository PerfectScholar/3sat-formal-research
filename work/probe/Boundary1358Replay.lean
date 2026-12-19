import ResidualMonotoneSelectorBoundaryNative
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)

private def p : Plan :=
  ([],([((0,1),[(10,true)]),((2,3),[(20,false)])],[[(0,1)]]))

private def linked (bridge : Nat) : Closed :=
  ([⟨[10,11],false⟩,⟨[bridge,12],false⟩,⟨[20,21],false⟩], [[(12,false)],[(20,true)]])

private def counts (c : Closed) : Nat × Nat := (c.1.length,c.2.length)

#eval [11,31].map fun n =>
  let c := linked n
  let split := splitCore p c
  (reachable c (deltaSeeds p),counts split.1,counts split.2,solveSplit p split)

private def independent (dead : Bool) : Plan :=
  (((List.range 8).map fun i => [(100+i,true)]) ++ (if dead then [[]] else []),p.2)

#eval [false,true].map fun dead =>
  let q := independent dead
  let split := splitCore q (closeCore q.1)
  (counts split.1,counts split.2,solvePlan q)

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def pins : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip => (runCNF (sample flip,[]),runCNF (sample flip,pins))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary
