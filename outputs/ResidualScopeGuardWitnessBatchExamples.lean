import ResidualScopeGuardWitnessBatch
import ResidualSemanticSupportPairProjection

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Examples

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.ProjectionWidth

def control (b : Bool) : CNF Nat :=
  [[(0,true),(2,true)],[(0,true),(3,true)],[(0,false),(1,b)],
    [(2,false),(4,true)],[(3,false),(4,true)],[(4,false)],[(1,true),(5,false)],[(5,true)]]

def repeated (b : Bool) : CNF Nat := control b ++ control b

def target (b : Bool) : CNF Nat :=
  [[(1,b),(4,true)],[(1,b),(4,true)],[(4,false)],[(1,true)]]

theorem previous_retains (b : Bool) :
    SemanticSupport.PairComponents.project (repeated b) = repeated b :=
  SemanticSupport.PairComponents.doubled_fixed (control b)

theorem repeated_retracts (b : Bool) :
    contract (repeated b) = target b ++ target b := by
  cases b <;> decide +kernel

theorem opposite_verdicts (b : Bool) : TwoSAT.solve (contract (repeated b)) = b := by
  rw [repeated_retracts]
  cases b <;> decide +kernel

theorem repeated_exact (b : Bool) : (repeated b).Satisfiable ↔ b = true := by
  have shape : ∀ r ∈ contract (repeated b), r.length ≤ 2 := by
    rw [repeated_retracts]
    cases b <;> decide +kernel
  rw [← contract_sat]
  exact ((TwoSAT.solve_eq_true_iff _).trans (and_iff_right shape) |>.symm).trans
    (by rw [opposite_verdicts])

def cycle : CNF Nat := [[(0,true)],[(1,true)],[(0,false),(1,false)]]

def unsafeTable : Table := [(0,some (some (1,false))),(1,some (some (0,false)))]

theorem exterior_guard_needed :
    BinarySubstitution.valid cycle ((0,false),(1,false)) = true ∧
    BinarySubstitution.valid cycle ((1,false),(0,false)) = true ∧
    (rewrite unsafeTable cycle).Satisfiable ∧ ¬ cycle.Satisfiable ∧ contract cycle = cycle := by
  have fails : TwoSAT.solve cycle = false := by decide +kernel
  have width : ∀ r ∈ cycle, r.length ≤ 2 := by decide +kernel
  refine ⟨by decide +kernel,by decide +kernel,⟨fun _ => false,by decide +kernel⟩,?_,by decide +kernel⟩
  intro bad
  have wrong := (TwoSAT.solve_eq_true_iff _).mpr ⟨width,bad⟩
  simp [fails] at wrong

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.WitnessBatch.Examples
