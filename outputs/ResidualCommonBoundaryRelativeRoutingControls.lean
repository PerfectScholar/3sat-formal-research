import ResidualCommonBoundaryRelativeRoutingNative
import ResidualCommonBoundaryRelativeWidth

namespace CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting.Controls

open Cslib.Logic.PL

def key : Key := ((0,true),(1,true))

def xorTail : CNF Nat := [[(2,true),(3,true)],[(2,false),(3,false)]]

def frame (linked : Bool) : CNF Nat :=
  [[(2,true),(3,true)],[(2,false),(4,true)],[(4,!linked),(3,false)]]

def localQuestion (linked : Bool) : RelativeUnits.Query := ((frame linked,xorTail),[2,3,4])

def raw (linked : Bool) : CNF Nat :=
  [[(0,true),(2,true),(10,true)],[(1,true),(3,true),(10,false)],
   [(0,true),(2,false),(11,true)],[(1,true),(3,false),(11,false)]] ++ frame linked

theorem same_incidence :
    (raw true).map (List.map Prod.fst) = (raw false).map (List.map Prod.fst) := rfl

theorem path_prevents_all_bad_pairs :
    RelativeUnits.run (localQuestion true) = some [] ∧
      RelativeUnits.run (localQuestion false) = none := by
  decide +kernel

theorem raw_recovers_through_context :
    UnitRouting.offer (raw true) = none ∧
      (offer (raw true)).map (List.map List.length) = some [2,2] ∧
        sharedScan (snapshot (raw false)).2 = none := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem bad_no_unit : RelativeUnits.run (localQuestion false) = none :=
  path_prevents_all_bad_pairs.2

theorem broken_path_needs_selector {g : CNF Nat} (width : ∀ r ∈ g,r.length ≤ 3) :
    ¬ ∀ a, (frame false).eval a = true →
      (g.eval a = true ↔ (pairRow key).eval a = true ∨
        GuardedCoreProjection.Projects xorTail [2,3,4] a) := by
  intro possible
  have small : RelativeUnits.Binary (frame false) := by unfold RelativeUnits.Binary frame; decide +kernel
  have thin : RelativeUnits.Binary xorTail := by unfold RelativeUnits.Binary xorTail; decide +kernel
  have apart : key.1.1 ≠ key.2.1 := by decide
  have outside : WidthCriterion.supportedAway key [2,3,4] := by
    unfold WidthCriterion.supportedAway key
    decide
  have covered : (frame false).vars ⊆ [2,3,4] := by
    intro v hv
    change v ∈ ([2,3,2,4,4,3] : List Nat) at hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv ⊢
    tauto
  obtain ⟨u,found⟩ := (RelativeWidth.contextual_auxiliary_free_iff_run small thin apart outside covered).mpr
    ⟨g,width,possible⟩
  change RelativeUnits.run (localQuestion false) = some u at found
  rw [bad_no_unit] at found
  cases found

#print axioms same_incidence
#print axioms path_prevents_all_bad_pairs
#print axioms raw_recovers_through_context
#print axioms broken_path_needs_selector

end CanonicalResidual.PrivateLinkComponents.Projection.CommonBoundary.RelativeRouting.Controls
