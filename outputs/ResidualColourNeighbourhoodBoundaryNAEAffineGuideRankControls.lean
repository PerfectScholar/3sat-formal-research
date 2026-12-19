import ResidualColourNeighbourhoodBoundaryNAEAffineGuideRankLimit

namespace CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch

set_option maxRecDepth 24500
set_option maxHeartbeats 16500000

private def separated : Formula :=
  [[(11,true),(12,true),(13,true)],[(21,true),(22,true),(23,true)]]

theorem linked_control :
    accepts 2 (linked 3) = false ∧ accepts 3 (linked 3) = true ∧
      visits 3 (chart (linked 3),linked 3) = 4 ∧
      reduce 2 (linked 3) = linked 3 ∧ reduce 3 (linked 3) = [] ∧ solve 3 (linked 3) = some true := by
  refine ⟨?_,(linked_budget_exact 3 3).mpr le_rfl,by decide +kernel,linked_reduce_stuck (by decide),by decide +kernel,by decide +kernel⟩
  exact Bool.eq_false_of_not_eq_true (fun yes => by have := (linked_budget_exact 3 2).mp yes; omega)

theorem separated_control :
    accepts 1 separated = false ∧ accepts 2 separated = true ∧
      visits 2 (chart separated,separated) = 13 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel⟩

#eval (accepts 2 (linked 3),accepts 3 (linked 3),visits 3 (chart (linked 3),linked 3),
  (reduce 3 (linked 3)).length,visits 2 (chart separated,separated))

#print axioms linked_control
#print axioms separated_control

end CanonicalResidual.NAE.LowOccurrence.NeutralWires.AffineGuide.RankSearch
