import ResidualPhaseOneOppositionPivot

namespace CanonicalResidual.ProjectionWidth.OneOpposition

open Cslib.Logic.PL

private def opposite : CNF Nat :=
  [[(0,true),(1,false)],[(0,true),(2,true),(3,true)],
    [(0,false),(1,true)],[(0,false),(4,true),(5,true)]]

theorem drops_wide_consensus :
    PrimeBasis.alignedCheck (PrimeBasis.sides (opposite,0)) = false ∧
    PrimeBasis.hasWide (PrimeBasis.sides (opposite,0)) = true ∧
    ready (focus ((opposite,0),1)) = true ∧ (tryAt (opposite,0)).map List.length = some 2 ∧
    PrimeBasis.pack (rebuild (focus ((opposite,0),1))) =
      PrimeBasis.pack [[(1,true),(2,true),(3,true)],[(1,false),(4,true),(5,true)]] := by
  decide +kernel

private def commonObligation : Query :=
  (([[(1,false)],[(2,true),(3,true)]], [[(1,true)],[(2,true),(3,true)],[(4,true)]]),1)

theorem common_obligation_is_unguarded :
    (formThree commonObligation).isSome = true ∧ (rebuild commonObligation).length = 2 ∧
    PrimeBasis.pack (rebuild commonObligation) = PrimeBasis.pack [[(2,true),(3,true)],[(1,false),(4,true)]] := by
  decide +kernel

private def wideSurvives : Query :=
  (([[(2,true),(3,true)],[(1,false),(6,true)]], [[(4,true),(5,true)],[(1,true),(7,true)]]),1)

theorem wide_survives_switch : ready wideSurvives = true ∧ formThree wideSurvives = none := by
  decide +kernel

theorem wide_switch_requires_wide_clause {g : CNF Nat}
    (models : ∀ a, g.eval a = true ↔ Unate.model wideSurvives.1 a) : ∃ r ∈ g, 3 < r.length := by
  by_contra! no
  have impossible := (formThree_complete wide_survives_switch.1).mpr ⟨g,no,models⟩
  simp [wide_survives_switch.2] at impossible

end CanonicalResidual.ProjectionWidth.OneOpposition

#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.drops_wide_consensus
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.common_obligation_is_unguarded
#print axioms CanonicalResidual.ProjectionWidth.OneOpposition.wide_switch_requires_wide_clause
