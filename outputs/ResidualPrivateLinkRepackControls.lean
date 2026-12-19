import ResidualPrivateLinkRepackNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.Repack.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
  (NoTriangle)

def path (closing : Literal Nat) : CNF Nat :=
  [[(10,true),(1,true),(2,true)],[(10,false),(11,true),(3,true)],
   [(11,false),(12,true),(4,true)],[(12,false),closing,(5,true)],[(1,true),(6,true),(7,true)]]

theorem path_shapes :
    (HornPair.LinearThree (path (1,true)) ∧ NoTriangle (path (1,true))) ∧
      (HornPair.LinearThree (path (1,false)) ∧ NoTriangle (path (1,false))) ∧
      (HornPair.LinearThree (path (8,true)) ∧ NoTriangle (path (8,true))) := by
  refine ⟨?_,?_,?_⟩ <;> unfold path HornPair.LinearThree NoTriangle <;> decide +kernel

theorem repeated_sign_reduces_one :
    WidthSafe.ready (path (1,true),0) = false ∧ ready (path (1,true),0) = true ∧
      (read (path (1,true),0)).2.length = 5 ∧
      (body (read (path (1,true),0))).length = 3 ∧
      ((prepare (path (1,true))).map List.length) = [3,3,3,3] := by
  decide +kernel

theorem fresh_boundary_stays :
    (read (path (8,true),0)).2.length = 6 ∧ ready (path (8,true),0) = false ∧
      prepare (path (8,true)) = path (8,true) := by
  decide +kernel

theorem opposite_sign_removes_all_four :
    (path (1,true)).map (List.map Prod.fst) = (path (1,false)).map (List.map Prod.fst) ∧
      prepare (path (1,false)) = [[(1,true),(6,true),(7,true)]] := by
  decide +kernel

theorem fresh_path_minimum {g : CNF Nat} {aux : Finset Nat}
    (width : ∀ r ∈ g, r.length ≤ 3)
    (exact : WideAuxiliary.Represents g aux (read (path (8,true),0)).2) : 4 ≤ g.length :=
  rejected_body_cannot_shrink fresh_boundary_stays.2.1 width exact

#print axioms path_shapes
#print axioms repeated_sign_reduces_one
#print axioms fresh_boundary_stays
#print axioms opposite_sign_removes_all_four
#print axioms fresh_path_minimum

end CanonicalResidual.PrivateLinkComponents.Projection.Repack.Controls
