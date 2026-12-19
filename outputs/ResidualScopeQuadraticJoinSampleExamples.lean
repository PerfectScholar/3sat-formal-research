import ResidualScopeQuadraticJoinSampleBarrier
import ResidualScopeQuadraticJoinBoard
import ResidualScopeQuadraticTableHullBarrier

/-! Independent cubes compress, while disjoint indicators require the full product. -/
namespace CanonicalResidual.NAE.QuadraticMoments.JoinSample

open SameScopeTrim (Table words)
open ScopeAffineSamples (AffineReads)
open Cslib.Logic.PL Cslib.Complexity

private def leftCube : Table := ([0,1,2],words)

private def rightCube : Table := ([3,4,5],words)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem cube_row_count :
    (sample leftCube rightCube).2.length = 24 ∧
    (ScopePairLift.fuse leftCube rightCube).2.length = 64 := by
  decide +kernel

theorem cube_hull_retained (m : Point) :
    AffineReads (TableHull.expand (sample leftCube rightCube)) m ↔
      AffineReads (TableHull.expand (ScopePairLift.fuse leftCube rightCube)) m :=
  sampled_quadratic_hull _ _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem cube_missing_exact_row :
    ScopeConsistency.Reads (ScopePairLift.fuse leftCube rightCube) (fun _ => true) ∧
      ¬ ScopeConsistency.Reads (sample leftCube rightCube) (fun _ => true) := by
  unfold ScopeConsistency.Reads
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem indicator_row_count :
    (sample (indicatorTable [0,1,2]) (indicatorTable [3,4,5])).2.length = 9 := by
  decide +kernel

theorem indicator_count_sharp {s : Table}
    (scope : s.1 = ScopePairLift.names (indicatorTable [0,1,2]) (indicatorTable [3,4,5]))
    (sub : s.2 ⊆ (ScopePairLift.fuse (indicatorTable [0,1,2]) (indicatorTable [3,4,5])).2)
    (hull : ∀ a, AffineReads (TableHull.expand
      (ScopePairLift.fuse (indicatorTable [0,1,2]) (indicatorTable [3,4,5]))) a →
      AffineReads (TableHull.expand s) a) : 9 ≤ s.2.length := by
  have apart : ∀ i ∈ ([3,4,5] : List Nat), i ∉ ([0,1,2] : List Nat) := by decide +kernel
  exact minimum_cells apart (by decide) (by decide) scope sub hull

theorem sparse_refuter_incomplete :
    ∃ f : CNF Nat, (∀ r ∈ f, r.length = 3) ∧ ¬ f.Satisfiable ∧
      refutes (ScopeConsistency.tables f) = false := by
  obtain ⟨edges,uniform,expands,bad⟩ := SparseConstruction.exists_expanding_uncolorable 4
  let f := encode edges
  let ts := TableHull.lifted (ScopeConsistency.tables f)
  obtain ⟨fixed,live⟩ := TableHull.expanded_full_hull_fixed uniform expands
  have sits : XORSAT.Satisfiable (ScopeAffineSamples.board ts) := by
    by_cases empty : ts = []
    · exact ⟨fun _ => false,by simp [empty,ScopeAffineSamples.board,AffineSystem.Holds]⟩
    · obtain ⟨t,used⟩ := List.exists_mem_of_ne_nil _ empty
      have more : t.2 ≠ [] := by
        intro gone
        have dead : ScopeConsistency.emptyTable ts = true :=
          List.any_eq_true.mpr ⟨t,used,by simp [gone]⟩
        exact Bool.false_ne_true (live.symm.trans dead)
      obtain ⟨w,seen⟩ := List.exists_mem_of_ne_nil _ more
      have check := ((ScopeAffineFeedback.advance_fixed_iff ts).mp fixed t used w seen).2
      obtain ⟨m,model,_⟩ := (ScopeAffineFeedback.testWord_exact ..).mp check
      exact ⟨m,model⟩
  have open_ : refutes (ScopeConsistency.tables f) = false := by
    rw [refutes,identical_initial_answer,(XORSAT.solve_eq_true_iff _).mpr sits]
    rfl
  refine ⟨f,fun r used => (uniform_encode _ uniform r used).1,?_,open_⟩
  rintro ⟨a,ha⟩
  exact bad ⟨a,eval_encode.mp ha⟩

end CanonicalResidual.NAE.QuadraticMoments.JoinSample
