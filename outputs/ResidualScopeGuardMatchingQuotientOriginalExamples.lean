import ResidualScopeGuardMatchingQuotientOriginal
import ResidualScopeGuardMatchingQuotientExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient.Examples

open Cslib.Logic.PL

def coveredUnsat : CNF Nat := [(0,false),(0,false),(0,false)] :: covered

theorem same_unit_constraint_opposite_source_answers :
    (planFormula covered).map compile = some [[(1,false)]] ∧
    (planFormula coveredUnsat).map compile = some [[(1,false)],[(1,false)]] ∧
    solveFormula coveredUnsat = some true ∧
    decideOriginal covered = some true ∧ decideOriginal coveredUnsat = some false := by
  decide +kernel

theorem satisfiable_without_cover_declines :
    noCover.Satisfiable ∧ solveFormula noCover = some false ∧ decideOriginal noCover = none := by
  exact ⟨noCover_original_sat,by decide +kernel⟩

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient.Examples
