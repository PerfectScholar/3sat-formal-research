import ResidualIncidencePhaseIdentificationDirectedCriticalRowsEntry

namespace CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 4200000

def fixture (lastSign : Bool) : Rows :=
  [[(2,false),(4,true)],[(4,true),(3,false)],[(0,false),(5,true)],[(1,false),(5,true)],
   [(5,false),(4,true),(6,true)],[(5,false),(4,true),(6,lastSign)]]

def repeatedTail : Clause' := [(4,true)]

theorem two_jobs_share_one_build :
    ((jobs (fixture false)).filter (fun j => j.2 == repeatedTail)).length = 2 ∧
      ((buildCache (fixture false) (jobs (fixture false))).filter (fun c => c.1 == repeatedTail)).length = 1 := by
  decide +kernel

theorem old_single_row_scan_misses :
    Directed.certifies (fixture false) (0,2,false) = false ∧
      Directed.certifies (fixture false) (1,3,false) = false := by
  decide +kernel

theorem joint_rows_produce_different_packet_answers :
    noWrong (OracleTable.build (packet (fixture false) repeatedTail)) 0 false false = true ∧
      noWrong (OracleTable.build (packet (fixture false) repeatedTail)) 1 false false = true ∧
      noWrong (OracleTable.build (packet (fixture true) repeatedTail)) 0 false false = false := by
  decide +kernel

theorem both_compiled_packets_are_exact :
    ExactRows.check (fixture false) (packet (fixture false) repeatedTail) = true ∧
      ExactRows.check (fixture true) (packet (fixture true) repeatedTail) = true := by
  decide +kernel

theorem approved_copies :
    approves (reports (fixture false)) (0,2,false) = true ∧
      approves (reports (fixture false)) (1,3,false) = true := by
  decide +kernel

theorem negative_has_explicit_counterexample : ¬ Safe (fixture true) (0,2,false) := by
  intro good
  let a : Nat → Bool := fun v => [0,5,6].contains v
  have yes : (fixture true).eval a = true := by decide +kernel
  have no : (fixture true).eval (move (0,2,false) a) = false := by decide +kernel
  exact Bool.false_ne_true (no.symm.trans (good a yes))

theorem automatic_graph_has_both_copies :
    Reachability.Arc (discover (fixture false)).2 0 2 ∧
      Reachability.Arc (discover (fixture false)).2 1 3 := by
  have step₀ : candidate (fixture false) (reports (fixture false)) 0 2 = some (0,2,false) := by
    have h := approved_copies.1
    simp [candidate,h]
  have step₁ : candidate (fixture false) (reports (fixture false)) 1 3 = some (1,3,false) := by
    have h := approved_copies.2
    simp [candidate,h]
  refine ⟨⟨(0,2,false),?_,rfl,rfl⟩,⟨(1,3,false),?_,rfl,rfl⟩⟩
  · exact List.mem_flatMap.mpr ⟨0,by decide +kernel,List.mem_flatMap.mpr
      ⟨2,by decide +kernel,by simp [step₀]⟩⟩
  · exact List.mem_flatMap.mpr ⟨1,by decide +kernel,List.mem_flatMap.mpr
      ⟨3,by decide +kernel,by simp [step₁]⟩⟩

#print axioms two_jobs_share_one_build
#print axioms old_single_row_scan_misses
#print axioms joint_rows_produce_different_packet_answers
#print axioms both_compiled_packets_are_exact
#print axioms approved_copies
#print axioms negative_has_explicit_counterexample
#print axioms automatic_graph_has_both_copies

end CanonicalResidual.LocalClauseRepair.IndependentPhaseCover.Recoding.Indexed.Incidence.PhaseIdentification.Directed.CriticalRows.Controls
