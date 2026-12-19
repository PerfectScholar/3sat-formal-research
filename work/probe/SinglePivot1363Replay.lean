import ResidualSinglePivotSemanticHardnessControls
import ResidualSinglePivotSemanticHardnessNative

namespace CanonicalResidual.SinglePivotSemantic

open Cslib.Logic.PL
open PairEraseSemantic (guarded emptyCube)
open CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies.Structural.Chains.GuardedContraction.Monotone.Shared.Boundary.AffineInterface.ClausePeel.Collective

#eval [emptyCube,missing].map fun f =>
  let q := wrap f
  let original := recover (BoundedPivot.outsideRows (q,0))
  (f.length,q.length,original == some f,q.eval (fun n => n == 2),
    BinaryReadout.criterion [] (q,0))

#eval (candidate malformed == emptyCube,recover malformed)

#eval let g := BinaryReadout.hardExterior.relabel canonicalName
  (g.length,recover g == some emptyCube,
    (recover g).map fun f => f.length)

end CanonicalResidual.SinglePivotSemantic

