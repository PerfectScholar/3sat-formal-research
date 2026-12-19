import ResidualScopeGuardMatchingQuotientEntry
import ResidualScopeGuardAnchorSelectorExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient.Examples

open Cslib.Logic.PL

def localChoices : Board := ([(0,1),(2,3),(4,5)],[[0,2,99],[0,1,2],[0,2,2],[0,2,4]])

theorem shared_pair_deletes_and_shortens :
    valid localChoices.1 = true ∧ compile localChoices = [[(1,false),(3,false)],[(1,false),(3,false),(5,false)]] := by
  decide +kernel

def covered : CNF Nat := [[(0,true),(1,true),(1,true)],[(0,true),(0,true),(0,true)]]

def noCover : CNF Nat := [(1,true),(1,true),(1,true)] :: covered

theorem new_binary_decisions :
    (GuardAnchorSelector.compile covered).any (fun r => decide (2 < r.length)) = true ∧
    solveFormula covered = some true ∧ solveFormula noCover = some false := by
  decide +kernel

theorem noCover_original_sat : noCover.Satisfiable := ⟨fun _ => true,by decide +kernel⟩

theorem rejects_nonmatching_and_triples :
    reduce (GuardAnchorSelector.prepare (([] : CNF Nat),[0,1,2]),[[0]]) = none ∧
    reduce (GuardAnchorSelector.prepare (GuardAnchorSelector.Examples.odd,[0,1,2]),[[0]]) = none := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardMatchingQuotient.Examples
