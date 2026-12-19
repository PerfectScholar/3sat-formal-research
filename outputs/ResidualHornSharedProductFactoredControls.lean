import ResidualHornSharedProductFactored

namespace CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored

open Cslib.Logic.PL Cslib.Complexity
open SharedJoinHardness (Frames)

set_option maxRecDepth 22000
set_option maxHeartbeats 4000000

private def overlap : Frames :=
  ([[(0,false),(1,true)],[(2,true),(1,false)],[(1,true),(3,true)]],[⟨[0,1,2],false⟩])

theorem affine_merge_before_expansion :
    (reduce overlap).1 = [[(1,true),(3,true)]] ∧
    AffineWidthTwo.implies ((reduce overlap).2,AffineClauseLearning.pin (0,false)) = true ∧
    (Coordinates.makeKernel overlap).1.length = 3 ∧ (makeKernel overlap).1.length = 2 ∧
    (Coordinates.job (Coordinates.makeKernel overlap)).2.1.length = 3 ∧
    (Coordinates.job (makeKernel overlap)).2.1.length = 1 := by decide +kernel

private def full : Frames := (overlap.1.take 2,overlap.2)

theorem certified_without_product_expansion :
    (reduce full).1 = [] ∧ attempt full = some true := by decide +kernel

private def impossible : Frames := (full.1 ++ [[(0,true)]],full.2)

theorem refuted_without_product_expansion :
    XORSAT.solve impossible.2 = true ∧ XORSAT.solve (reduce impossible).2 = false ∧
    attempt impossible = some false := by decide +kernel

private def intersecting : Frames := ([[(0,true),(1,true)],[(1,true),(2,true)]],[])

theorem intersecting_nonaffine_union_is_retained :
    reduce intersecting = intersecting ∧ attempt intersecting = none := by decide +kernel

end CanonicalResidual.PhaseJoin.AffineObservationRank.HornMinimumSamples.SharedQuadratic.Factored
