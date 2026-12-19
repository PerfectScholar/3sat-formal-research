import ResidualPairExactRowEntry
import ResidualPairRowSummaryClosure

namespace CanonicalResidual.PairExactRow.Controls

open Cslib.Logic.PL

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

private def switched (sign : Bool) : CNF Nat :=
  [[(0,true),(1,false),(2,true)],[(0,true),(1,true),(2,true)],
   [(0,false),(1,false),(3,true)],[(0,false),(1,true),(3,sign)]]

private def target : Clause Nat := [(2,true),(3,true)]

theorem absent_from_old_candidate_pool : target ∉ PairRowSummary.candidates (switched true) := by
  intro used
  obtain ⟨r,hr,sub⟩ := PairRowSummary.candidate_parent used
  simp only [switched,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl <;> exact (by decide +kernel : ¬ target.Sublist _) sub

theorem reconstructed_binary : summarize (switched true,(0,1)) = some [target] := by
  decide +kernel

theorem selected_pair_reduces : tryPair (switched true,(0,1)) = some [target] := by
  decide +kernel

theorem automatic_reduces : (step (switched true)).length < (switched true).length := by
  decide +kernel

theorem sign_change_erases : summarize (switched false,(0,1)) = some [] := by
  decide +kernel

private def bothUnits : CNF Nat :=
  [[(0,true),(2,true)],[(0,false),(2,true)],[(1,true),(3,true)],[(1,false),(3,true)]]

theorem two_independent_requirements_declined : summarize (bothUnits,(0,1)) = none := by
  decide +kernel

theorem declined_is_not_one_clause : ¬ ∃ r : Clause Nat, ∀ a : Nat → Bool,
    (PairProjection.localProjection (bothUnits,(0,1))).eval a = true ↔ r.eval a = true := by
  have width : ∀ r ∈ bothUnits,r.length ≤ 3 := by
    intro r hr
    simp only [bothUnits,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> decide
  rw [← summarize_decides _ width,two_independent_requirements_declined]
  decide

end CanonicalResidual.PairExactRow.Controls
