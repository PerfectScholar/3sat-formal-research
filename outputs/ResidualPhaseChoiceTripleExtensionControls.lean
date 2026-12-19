import ResidualPhaseChoiceTripleExtension
import ResidualPhaseChoiceTwoSupportBarrier
import ResidualPhaseChoiceTwoSupportControls

namespace CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension.Controls

open Cslib.Logic.PL
open TwoSupport.Barrier (shiftedClique)
open ScopeConsistency (emptyTable mass)

set_option maxHeartbeats 14000000
set_option maxRecDepth 19000

theorem shifted_seed_nonempty : emptyTable (tables shiftedClique true) = false := by
  decide +kernel

theorem shifted_seed_changes_after_one_pass :
    emptyTable (ScopeConsistency.step (tables shiftedClique true)) = true := by
  let r : Domain := ([(0,true),(1,true),(2,true)],0)
  let t := table shiftedClique true (r,r,r)
  have row : r ∈ shiftedClique.1 := by decide +kernel
  have listed : t ∈ tables shiftedClique true := List.mem_map_of_mem
    (scopes_exact.mpr ⟨row,row,row,le_rfl,le_rfl⟩)
  have dead : (ScopeConsistency.retain (tables shiftedClique true) t).2.isEmpty = true := by decide +kernel
  exact List.any_eq_true.mpr ⟨_,List.mem_map_of_mem listed,dead⟩

theorem shifted_refuted : follow shiftedClique = some true := by
  have fuel : 1 ≤ mass (tables shiftedClique true) := by decide +kernel
  have finished : refutes shiftedClique = true :=
    ScopeConsistency.empty_close_of_prefix fuel (by simpa using shifted_seed_changes_after_one_pass)
  simp [follow,finished]

theorem equality_still_accepted :
    follow (FunctionalContract.Controls.exampleState false false) = some false := by
  let s := FunctionalContract.Controls.exampleState false false
  have model : Model s := FunctionalContract.Controls.shifted_obstruction_exact.1
  have unique : Unique s := by
    change [0,1,2,3].Nodup
    decide
  have no : refutes s ≠ true := fun hit => refutes_sound unique hit model
  simpa [follow,s,no] using TwoSupport.Controls.equality_decides

theorem shifted_internal_only_fixed :
    ScopeConsistency.step (tables shiftedClique false) = tables shiftedClique false := by
  let ts := tables shiftedClique false
  have pass : ts.all (fun t => t.2.all (ScopeConsistency.supported ts t)) = true := by decide +kernel
  apply (ScopeConsistency.step_fixed_iff ts).mpr
  intro t used w mode
  exact (ScopeConsistency.supported_exact ..).mp (List.all_eq_true.mp (List.all_eq_true.mp pass t used) w mode)

theorem shifted_internal_only_nonempty : emptyTable (tables shiftedClique false) = false := by
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoicePair.TripleExtension.Controls
