import ResidualScopeGuardWitnessChains
import ResidualScopeGuardWitnessBatchExamples

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains.Examples

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth

def chain (b : Bool) : CNF Nat :=
  [[(0,true)],[(1,true)],[(0,false),(1,true)],[(1,false),(2,b)]]

theorem chain_comparison (b : Bool) :
    WitnessBatch.contract (chain b) = [[(0,true)],[(2,b)],[(0,false),(2,b)]] ∧
    contract (chain b) = [[(2,b)],[(2,b)]] := by
  cases b <;> decide +kernel

theorem chain_extension (b : Bool) (a : Nat → Bool) :
    (∃ c : Nat → Bool, (∀ v, lookup (raw (chain b)) v = none → c v = a v) ∧ (chain b).eval c = true)
      ↔ a 2 = b := by
  rw [← contract_projects,(chain_comparison b).2]
  simp [CNF.eval_cons,Clause.eval_cons,Literal.eval]

def positiveCycle : CNF Nat := [[(0,true)],[(1,true)],[(0,false),(1,true)],[(1,false),(0,true)]]

theorem positive_cycle_closes : WitnessBatch.contract positiveCycle = positiveCycle ∧ contract positiveCycle = [] := by
  decide +kernel

theorem negative_cycle_keeps_representative :
    WitnessBatch.contract WitnessBatch.Examples.cycle = WitnessBatch.Examples.cycle ∧
    lookup (raw WitnessBatch.Examples.cycle) 1 = none ∧
    contract WitnessBatch.Examples.cycle = [[(1,false)],[(1,true)]] ∧
    TwoSAT.solve (contract WitnessBatch.Examples.cycle) = false := by
  decide +kernel

def asymmetricNegative : CNF Nat := [[(2,true)],[(1,true)],[(2,false),(1,false)],[(1,false),(3,true)]]

theorem asymmetric_negative_closes :
    WitnessBatch.contract asymmetricNegative = asymmetricNegative ∧
    lookup (raw asymmetricNegative) 2 = some (some (1,false)) ∧
    lookup (raw asymmetricNegative) 1 = none ∧
    contract asymmetricNegative = [[(1,false)],[(1,true)],[(1,false),(3,true)]] := by
  decide +kernel

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Chains.Examples
