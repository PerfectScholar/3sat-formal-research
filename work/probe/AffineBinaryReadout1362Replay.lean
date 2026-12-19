import ResidualMonotoneSelectorAffineBinaryReadoutControls
import ResidualOppositeBinarySettleBasisControls

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

open Cslib.Logic.PL
open CanonicalResidual.OppositeBinaryBalance.SettleBasis (sourceControl)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors

#eval [true,false].map fun b =>
  let r := endpoint 0
  let piece := conditioned (withSquare b) r
  let cache := build piece [r]
  ((SeedBinary.compile piece).isSome,cache.2.length,blocked piece r,
    binaryRefute cache r,criterion [] (squarePivot b))

#eval [true,false].map fun b =>
  let r := endpoint 0
  let piece := conditioned (affineExterior b) r
  binaryRefute (build piece [r]) r

#eval let r := endpoint 0
  let piece := conditioned ([],hardExterior) r
  (hardExterior.length,(build piece [r]).2.length,blocked piece r,binaryRefute (build piece [r]) r)

private def rename (n : Nat) : Nat := 11 * Equiv.swap (0 : Nat) 3 n + 97

private def sample (flip : Bool) : CNF Nat :=
  ((Copies.compile (sourceControl flip,[],[])).relabel rename).reverse

private def pins : Pins := [(rename 0,true),(rename 3,true)]

#eval [false,true].map fun flip => (runCNF (sample flip,[]),runCNF (sample flip,pins))

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective.BinaryReadout

