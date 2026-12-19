import ResidualCommonBoundaryUnitRoutingNative

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting.Controls

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope

def key : Key := ((0,true),(1,true))

def outside : CNF Nat := [[(2,true),(4,true),(5,true)],[(3,true),(6,true),(7,true)]]

def source (same : Bool) : CNF Nat :=
  [[(0,true),(2,true),(10,true)],[(1,true),(3,true),(10,false)],
   [(0,true),(2,false),(11,true)],[(1,true),(3,same),(11,false)]] ++ outside

def reduced (same : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true),(3,true)],[(0,true),(1,true),(2,false),(3,same)]] ++ outside

theorem same_incidence :
    (source true).map (List.map Prod.fst) = (source false).map (List.map Prod.fst) := rfl

theorem raw_unit_fold :
    (offer (source true)).map (List.map List.length) = some [3,3,3] ∧
      plan (reduced true,key) = some (outside ++ [[(0,true),(1,true),(3,true)]]) := by
  decide +kernel

theorem raw_overlap_declines :
    offer (source false) = none ∧ plan (reduced false,key) = none := by
  decide +kernel

theorem same_visible_pair_requires_selector {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3) :
    ¬ ∀ a, g.eval a = true ↔ (pairRow key).eval a = true ∨
      GuardedCoreProjection.Projects (tails (reduced false,key)) (surface (reduced false,key)) a := by
  intro possible
  have enabled : admitted (reduced false,key) = true := by decide +kernel
  have refuses : UnitProjection.test (GuardImplicationTable.build (tails (reduced false,key)))
      (surface (reduced false,key)) = false := by decide +kernel
  have h := (inactive_head_minimum_auxiliary enabled).mpr ⟨g,width,possible⟩
  rw [refuses] at h
  exact Bool.false_ne_true h

def forgetLeft : CNF Nat :=
  [[(0,true),(1,true),(2,true),(3,true)],[(0,true),(1,true),(2,false),(3,false)],
   [(3,true),(6,true),(7,true)]]

theorem private_coordinate_discharges_group :
    surface (forgetLeft,key) = [3] ∧
      plan (forgetLeft,key) = some [[(3,true),(6,true),(7,true)]] := by
  decide +kernel

#print axioms same_incidence
#print axioms raw_unit_fold
#print axioms raw_overlap_declines
#print axioms same_visible_pair_requires_selector
#print axioms private_coordinate_discharges_group

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.UnitRouting.Controls
