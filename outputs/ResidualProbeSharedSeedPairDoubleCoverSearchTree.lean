import ResidualProbeSharedSeedPairDoubleCoverSearchStep
import Mathlib.Data.Nat.Fib.Basic

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold

abbrev SearchResult := Bool × Nat

private def optionResult (go : SearchQuery → SearchResult) (q : Option SearchQuery) : SearchResult :=
  q.elim (false,0) go

def runSearch : Nat → SearchQuery → SearchResult
  | 0,_ => (false,0)
  | n+1,q =>
    let result := advance q
    match result.1 with
    | some answer => (answer,1)
    | none =>
      let a := optionResult (runSearch n) result.2.1
      let b := optionResult (runSearch n) result.2.2
      (a.1 || b.1,1+a.2+b.2)

private theorem root_fits (s : Nat) : 2 ≤ Nat.fib (s+3) := by
  have small : 3 ≤ s+3 := by omega
  exact (by decide : 2 ≤ Nat.fib 3).trans (Nat.fib_mono small)

private theorem two_child_count {a b s : Nat}
    (left : a = 0 ∨ (1 ≤ s ∧ a+1 ≤ Nat.fib (s+2)))
    (head : b = 0 ∨ (2 ≤ s ∧ b+1 ≤ Nat.fib (s+1))) :
    1+a+b+1 ≤ Nat.fib (s+3) := by
  have leftPos : 1 ≤ Nat.fib (s+2) := (by decide : 1 ≤ Nat.fib 1).trans (Nat.fib_mono (by omega))
  have rightPos : 1 ≤ Nat.fib (s+1) := (by decide : 1 ≤ Nat.fib 1).trans (Nat.fib_mono (by omega))
  have recurrence : Nat.fib (s+3) = Nat.fib (s+1)+Nat.fib (s+2) := Nat.fib_add_two (n := s+1)
  rcases left with rfl | ⟨_,leftSize⟩ <;> rcases head with rfl | ⟨_,headSize⟩ <;> omega

theorem run_search_exact_bound (fuel : Nat) (q : SearchQuery) (enough : slack q < fuel) :
    ((runSearch fuel q).1 = true ↔ Tie.FixedPoint.within q) ∧
      (runSearch fuel q).2+1 ≤ Nat.fib (slack q+3) := by
  induction fuel generalizing q with
  | zero => omega
  | succ n ih =>
    let o := advance q
    cases answer : o.1 with
    | some b =>
      have output : runSearch (n+1) q = (b,1) := by simp only [runSearch,← show o = advance q from rfl,answer]
      have sound : Tie.FixedPoint.within q ↔ b = true := by
        have spec : Tie.FixedPoint.within q ↔ stepAccepts o := advance_exact q
        simpa only [stepAccepts,answer] using spec
      rw [output]
      exact ⟨sound.symm,root_fits (slack q)⟩
    | none =>
      have bounds := advance_child_bounds q
      let a := optionResult (runSearch n) o.2.1
      let b := optionResult (runSearch n) o.2.2
      have optionFacts (slot : Option SearchQuery) (loss extra : Nat) (strict : 0 < loss) (total : loss+extra = 3)
          (gain : ∀ child, slot = some child → ChildBound q child loss) :
          ((optionResult (runSearch n) slot).1 = true ↔ ∃ r, slot = some r ∧ Tie.FixedPoint.within r) ∧
          ((optionResult (runSearch n) slot).2 = 0 ∨
            (loss ≤ slack q ∧ (optionResult (runSearch n) slot).2+1 ≤ Nat.fib (slack q+extra))) := by
        cases slot with
        | none => simp [optionResult]
        | some child =>
          have lossBound := (gain child rfl).slackLoss
          have leftOver : slack child < n := by omega
          obtain ⟨correct,count⟩ := ih child leftOver
          refine ⟨?_,.inr ⟨by omega,?_⟩⟩
          · simpa [optionResult] using correct
          · exact count.trans (Nat.fib_mono (by omega))
      obtain ⟨aSound,aSize⟩ := optionFacts o.2.1 1 2 (by decide) (by decide) bounds.1
      obtain ⟨bSound,bSize⟩ := optionFacts o.2.2 2 1 (by decide) (by decide) bounds.2
      have output : runSearch (n+1) q = (a.1 || b.1,1+a.2+b.2) := by
        simp only [runSearch,← show o = advance q from rfl,answer,a,b]
      have sound : Tie.FixedPoint.within q ↔
          (∃ r, o.2.1 = some r ∧ Tie.FixedPoint.within r) ∨ (∃ r, o.2.2 = some r ∧ Tie.FixedPoint.within r) := by
        have spec : Tie.FixedPoint.within q ↔ stepAccepts o := advance_exact q
        simpa only [stepAccepts,answer] using spec
      rw [output]
      refine ⟨?_,two_child_count aSize bSize⟩
      change (a.1 || b.1) = true ↔ Tie.FixedPoint.within q
      rw [Bool.or_eq_true,aSound,bSound]
      exact sound.symm

def solveMeasured (q : SearchQuery) : SearchResult :=
  if (vertices q.1).length ≤ q.2 then (true,1) else runSearch (slack q+1) q

def solve (q : SearchQuery) : Bool := (solveMeasured q).1

theorem solve_exact (q : SearchQuery) : solve q = true ↔ Tie.FixedPoint.within q := by
  by_cases h : (vertices q.1).length ≤ q.2
  · rw [solve,solveMeasured,ite_eq_left h]
    constructor
    · intro _
      have count : (vertices q.1).toFinset.card = (vertices q.1).length :=
        List.toFinset_card_of_nodup (List.nodup_dedup _)
      refine ⟨(vertices q.1).toFinset,?_,count.symm ▸ h⟩
      intro e present
      exact .inl (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,present,.inl rfl⟩))
    · intro _
      rfl
  · rw [solve,solveMeasured,ite_eq_right h]
    exact (run_search_exact_bound _ q (by omega)).1

theorem solve_search_tree_bound (q : SearchQuery) : (solveMeasured q).2+1 ≤ Nat.fib (slack q+3) ∧
    (solveMeasured q).2+1 ≤ Nat.fib (2*(vertices q.1).length+3) := by
  by_cases h : (vertices q.1).length ≤ q.2
  · rw [solveMeasured,ite_eq_left h]
    exact ⟨root_fits _,root_fits _⟩
  · rw [solveMeasured,ite_eq_right h]
    have result := (run_search_exact_bound (slack q+1) q (by omega)).2
    have smaller : slack q ≤ 2*(vertices q.1).length := by unfold slack; omega
    exact ⟨result,result.trans (Nat.fib_mono (by omega))⟩

open Cslib.Logic.PL Cslib.Complexity

def solveVertexCover (q : VertexCoverInstance) : Bool :=
  decide (q.k ≤ q.graph.vertices.toFinset.card) && solve (Tie.FixedPoint.clean q.graph,q.k)

theorem solve_vertex_cover_exact (q : VertexCoverInstance) : solveVertexCover q = true ↔ q ∈ VertexCover := by
  rw [solveVertexCover,Bool.and_eq_true,decide_eq_true_eq,solve_exact]
  exact (Tie.FixedPoint.source_exact q).symm

def solveSAT (f : CNF Nat) : Bool := solveVertexCover (IndependentSet.toVertexCover (SAT.toIndependentSet f))

theorem solve_sat_exact (f : CNF Nat) : solveSAT f = true ↔ f.Satisfiable := by
  exact (solve_vertex_cover_exact _).trans ((IndependentSet.toVertexCover_mem_iff _).trans (SAT.toIndependentSet_mem_iff _))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold
