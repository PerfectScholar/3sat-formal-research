
import ResidualPrivateLinkWidthSafe

namespace CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

private def tails (last : Bool) : CNF Nat :=
  [[(10,true),(1,true),(2,true)],[(10,false),(11,true),(3,true)],
   [(11,false),(12,true),(4,true)],[(12,false),(1,last),(5,true)],
   [(1,true),(6,true),(7,true)]]

theorem matched_paths :
    (tails true).map (List.map Prod.fst) = (tails false).map (List.map Prod.fst) := rfl

theorem path_shapes (last : Bool) : HornPair.LinearThree (tails last) ∧ NoTriangle (tails last) := by
  unfold HornPair.LinearThree NoTriangle
  cases last <;> decide +kernel

theorem same_sign_needs_width_five :
    (reduceAt (tails true,0)).map List.length = [3,5] ∧
      ready (tails true,0) = false ∧ prepare (tails true) = tails true := by
  decide +kernel

theorem opposite_sign_removes_path :
    (reduceAt (tails false,0)).map List.length = [3,6] ∧
      ready (tails false,0) = true ∧ prepare (tails false) = [[(1,true),(6,true),(7,true)]] := by
  decide +kernel

private def twoRows : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(0,false),(3,true),(4,true)]]

theorem width_four_is_attained :
    (localSummary (twoRows,0)).map List.length = [4] ∧ ready (twoRows,0) = false := by
  decide +kernel

private def square : CNF Nat :=
  [[(10,true),(13,false),(1,true)],[(11,true),(10,false),(2,true)],
   [(12,true),(11,false),(3,true)],[(13,true),(12,false),(4,true)]]

theorem cycle_needs_no_boundary :
    localSummary (square,0) = [] ∧ ready (square,0) = true ∧ prepare square = [] := by
  decide +kernel

#print axioms matched_paths
#print axioms path_shapes
#print axioms same_sign_needs_width_five
#print axioms opposite_sign_removes_path
#print axioms width_four_is_attained
#print axioms cycle_needs_no_boundary

end CanonicalResidual.PrivateLinkComponents.Projection.WidthSafe.Controls
