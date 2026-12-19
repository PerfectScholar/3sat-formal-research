import ResidualScopeGuardWitnessPropagationPrivateSplitJointComponentCuts

/-! Cases 1 and 4 are the exact CNFs in the other line's ResidualSymmetryCases.lean. -/
namespace ResidualSymmetryAgainst480

open Cslib.Logic.PL
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Propagation.PrivateSplit.Joint.ComponentCuts

set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def case1 : CNF Nat := [
  [(1, true), (2, true), (3, true)],
  [(1, false), (2, false), (3, false)],
  [(2, true), (3, true), (4, true)],
  [(2, false), (3, false), (4, false)],
  [(3, true), (4, true), (1, true)],
  [(3, false), (4, false), (1, false)],
  [(4, true), (1, true), (2, true)],
  [(4, false), (1, false), (2, false)]]

def case4 : CNF Nat := [
  [(1, false), (2, false), (3, true)],
  [(1, true), (2, true), (3, false)],
  [(1, false), (4, true), (5, true)],
  [(1, true), (4, false), (5, false)],
  [(2, false), (4, false), (6, true)],
  [(2, true), (4, true), (6, false)],
  [(3, false), (5, false), (6, false)],
  [(3, true), (5, true), (6, true)],
  [(7, false), (8, true), (9, true)],
  [(7, true), (8, false), (9, false)],
  [(7, false), (10, false), (11, false)],
  [(7, true), (10, true), (11, true)],
  [(8, true), (10, true), (12, false)],
  [(8, false), (10, false), (12, true)],
  [(9, true), (11, true), (12, true)],
  [(9, false), (11, false), (12, false)]]

theorem case1_one_level : solve 1 case1 = none := by decide +kernel
theorem case1_two_levels : solve 2 case1 = some true := by decide +kernel
theorem case4_one_level : solve 1 case4 = none := by decide +kernel
theorem case4_two_levels : solve 2 case4 = some true := by decide +kernel

end ResidualSymmetryAgainst480
