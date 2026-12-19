import ResidualIncidenceClauseSquareCutoff
import ResidualIncidenceClauseSquareNative

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 1750000

def binaryFixture : CNF Nat := [[(81,true),(22,true)],[(81,false),(33,true)]]

private theorem short : ∀ r ∈ binaryFixture, r.length ≤ 2 := by
  intro r seen
  simp only [binaryFixture,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl <;> decide

private theorem binary_satisfiable : binaryFixture.Satisfiable :=
  ⟨fun _ => true,by decide +kernel⟩

theorem binary_decides : solveSquareInput (build binaryFixture) = some true := by
  have ready := (solve_squared_defined (build binaryFixture)).mpr ⟨fun _ => 0,all_modes_for_width_two short _⟩
  have existsAssignment := (build_exact _ (fun c h => (short c h).trans (by decide))).mpr binary_satisfiable
  cases h : solveSquareInput (build binaryFixture) with
  | none => simp [h] at ready
  | some v =>
    have yes := (solve_squared_exact h).mpr existsAssignment
    rw [yes]

def contradictionFixture : CNF Nat := [[(81,true)],[(81,false)]]

private theorem source_sat : binaryFixture ∈ ThreeSAT :=
  ⟨fun c h => (short c h).trans (by decide),binary_satisfiable⟩

private theorem source_unsat : contradictionFixture ∉ ThreeSAT := by
  rintro ⟨_,a,h⟩
  cases k : a 81 <;> simp [contradictionFixture,CNF.eval_cons,Clause.eval_cons,Literal.eval,k] at h

theorem normalized_sat_still_abstains :
    (∃ w, SquareModel (hardSquare binaryFixture) w) ∧ solveSquareInput (hardSquare binaryFixture) = none :=
  (hard_square_exact binaryFixture).mp source_sat

theorem normalized_unsat_also_abstains :
    (¬ ∃ w, SquareModel (hardSquare contradictionFixture) w) ∧
      solveSquareInput (hardSquare contradictionFixture) = none := by
  refine ⟨fun sat => source_unsat ((hard_square_exact contradictionFixture).mpr ⟨sat,?_⟩),?_⟩
  · exact hard_square_abstains _
  · exact hard_square_abstains _

#print axioms binary_decides
#print axioms normalized_sat_still_abstains
#print axioms normalized_unsat_also_abstains

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.Controls
