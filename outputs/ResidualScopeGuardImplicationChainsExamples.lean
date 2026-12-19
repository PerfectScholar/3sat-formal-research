import ResidualScopeGuardImplicationChains
import ResidualScopeGuardResolutionChainsExamples
import ResidualScopeGuardMatchingQuotientOriginalExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains.Examples

open Cslib.Logic.PL
open GuardImplicationTable (build precedes)
open GuardMatchingQuotient.Examples (covered coveredUnsat noCover)

def force : CNF Nat := [[(0,false)],[(1,true)]]

theorem forced_and_unmentioned :
    precedes (build force) (0,true) (9,true) = true ∧
    precedes (build force) (9,false) (1,true) = true ∧
    precedes (build force) (0,false) (9,false) = false ∧
    precedes (build force) (9,true) (9,true) = true := by
  decide +kernel

def route : CNF Nat := [[(0,false),(1,true)],[(1,false),(2,true)]]

theorem transitive_and_one_way :
    precedes (build route) (0,true) (2,true) = true ∧
    precedes (build route) (2,true) (0,true) = false := by
  decide +kernel

theorem two_kinds_of_conflict :
    (build ([[]] : CNF Nat)).1 = true ∧ (build [[(4,false)],[(4,true)]]).1 = true := by
  decide +kernel

theorem diagnoses_cover_cases : solve covered = some true ∧ solve coveredUnsat = some false ∧
    solve noCover = some true := by
  decide +kernel

theorem fano_still_declines : solveLearning NAE.fano = none :=
  (solveLearning_eq _).trans GuardResolutionChains.Examples.fano_stalls.2.1

/-- info: some true -/
#guard_msgs in
#eval solveLearning GuardResolutionChains.Examples.delayed

end CanonicalResidual.PinSummary.ExteriorScope.GuardImplicationChains.Examples
