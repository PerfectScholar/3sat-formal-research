import ResidualTernaryPairFeedbackBarrier
import ResidualChoiceAffinePairNAEBarrierFano

/-! The binary consequences of every two groups can be trivial even for an unsatisfiable input. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise.Fano

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)
open ProjectionWidth.Unate (flip)

private def asRow (c : Clause Nat) : Row := (tripleOf c,(0,false))

private def asBlock (c : Clause Nat) : Block := blockFor [asRow c] (asRow c).2.1

set_option maxRecDepth 5000 in
private theorem start : prepare fano = ([],fano.map asBlock) := by decide +kernel

private theorem rowShape : fano.all (fun c => decide (Genuine c ∧ literals (asRow c).1 = c)) = true :=
  by decide +kernel

private theorem rowShape_of {c : Clause Nat} (hc : c ∈ fano) : Genuine c ∧ literals (asRow c).1 = c :=
  of_decide_eq_true (List.all_eq_true.mp rowShape c hc)

set_option maxRecDepth 5000 in
private theorem rowPairs : fano.all (fun c => fano.all (fun d =>
    decide (c = d ∨ d = c.map flip ∨ LinearMeet c d))) = true := by decide +kernel

theorem twoPins : TwoPins (prepare fano) := by
  intro b hb d hd x y a
  rw [start] at hb hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  obtain ⟨gc,sourceC⟩ := rowShape_of hc
  obtain ⟨ge,sourceE⟩ := rowShape_of he
  have modes : c = e ∨ e = c.map flip ∨ LinearMeet c e :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp rowPairs c hc) e he)
  have patch : ∃ t : Assignment, t x = a x ∧ t y = a y ∧ c.eval t = true ∧ e.eval t = true := by
    rcases modes with rfl | rfl | meet
    · exact equal_pair_completes gc x y a
    · exact opposite_pair_completes gc x y a
    · exact linear_pair_completes gc ge meet x y a
  obtain ⟨t,hx,hy,first,second⟩ := patch
  refine ⟨t,hx,hy,(singleton_model (asRow c) t).mpr ?_,(singleton_model (asRow e) t).mpr ?_⟩
  · rwa [sourceC]
  · rwa [sourceE]

theorem singleton : SingletonBank (prepare fano) := by
  intro b hb
  rw [start] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨genuine,source⟩ := rowShape_of hc
  refine ⟨asRow c,rfl,?_⟩
  have nd : (namesOf (literals (asRow c).1)).Nodup := source.symm ▸ genuine.2
  simpa [literals,ThreeDistinct,not_or,and_assoc] using nd

theorem stalled : (residual (prepare fano)).2.length = 14 ∧ attempt 0 fano = none := by
  let s := prepare fano
  have valid : CheckedInput s := load_checked _
  have base (a : Assignment) : s.1.eval a = true := by simp [s,start]
  have size : (residual s).2.length = 14 := by
    rw [twoPins_singleton_residual valid twoPins singleton base]
    change (prepare fano).2.length = 14
    rw [start]
    rfl
  have solveFrame (q : State) (shape : CheckedInput q) (pins : TwoPins q)
      (full : ∀ a : Assignment, q.1.eval a = true) : TwoSAT.solve (residual q).1 = true := by
    apply (TwoSAT.solve_eq_true_iff_mem _).mpr
    exact mem_TwoSAT.mpr ⟨train_binary q,fun _ => false,twoPins_train_taut shape pins full _⟩
  have noDecision (q : State) (many : (residual q).2.length = 14)
      (live : TwoSAT.solve (residual q).1 = true) : finishPair 0 q = none := by
    have notSmall : ¬ (residual q).2.length ≤ 2 := by simp [many]
    rw [finishPair,ite_eq_right notSmall,finish,ite_eq_left live,many]
    rfl
  exact ⟨size,noDecision s size (solveFrame s valid twoPins base)⟩

theorem unsat_stalled : ¬ fano.Satisfiable ∧ (residual (prepare fano)).2.length = 14 ∧ attempt 0 fano = none :=
  ⟨ProjectionWidth.AffinePairSaturation.NAEBarrier.fano_exposes_incompleteness.2.1,stalled⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise.Fano
