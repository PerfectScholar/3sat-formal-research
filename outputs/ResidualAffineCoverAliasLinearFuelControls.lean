import ResidualAffineCoverAliasLinearFuel

namespace CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.LinearFuel.Controls

open Cslib.Logic.PL

def repeated : CNF Nat := [[(0,true),(0,true),(0,true)]]

def unit : CNF Nat := [[(0,true)]]

theorem first_cleans_only : quotient repeated = unit := by decide +kernel

theorem second_erases_unit : quotient unit = [] := by decide +kernel

theorem cleanup_keeps_name_count :
    (quotient repeated).distinctVars.length = repeated.distinctVars.length := by
  rw [first_cleans_only]
  decide

theorem extra_round_required : ¬ Fixed (quotient^[repeated.distinctVars.length] repeated) := by
  change ¬ Fixed (quotient repeated)
  rw [first_cleans_only]
  change quotient unit ≠ unit
  rw [second_erases_unit]
  decide

theorem repeated_closes : close repeated = [] := by
  rw [close,(rounds repeated _).2]
  change quotient (quotient repeated) = []
  rw [first_cleans_only,second_erases_unit]

theorem normalized_one_needs_one : Normalized unit ∧ unit.distinctVars.length = 1 ∧ ¬ Fixed unit := by
  refine ⟨?_,rfl,?_⟩
  · intro r mem
    have same : r = [(0,true)] := List.mem_singleton.mp mem
    subst r
    decide
  · change quotient unit ≠ unit
    rw [second_erases_unit]
    decide

end CanonicalResidual.PhaseJoin.AffineCoverTwoCuts.Learning.Iteration.ProjectedSource.TriangleBarrier.AliasQuotient.Saturation.LinearFuel.Controls
