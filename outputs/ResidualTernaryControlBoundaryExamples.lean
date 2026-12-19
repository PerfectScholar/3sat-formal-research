import ResidualTernaryControlBoundary
import ResidualTernaryPairFeedbackFano

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Examples

open Cslib.Logic.PL Cslib.Complexity
open Feedback (SingletonBank ThreeDistinct)
open Feedback.Pairwise (TwoPins Genuine LinearMeet)

def cycle : CNF Nat := [
  [(0,true),(1,true),(4,true)],[(1,true),(2,true),(5,true)],
  [(2,true),(3,true),(6,true)],[(3,true),(0,true),(7,true)]]

private def asRow (c : Clause Nat) : Row := (tripleOf c,(0,false))

private def asBlock (c : Clause Nat) : Block := blockFor [asRow c] (asRow c).2.1

private def pivot : Block := asBlock [(0,true),(1,true),(2,true)]

private def pairedState : State := ([[(0,false)],[(1,true),(2,false)]],
  [pivot,asBlock [(1,true),(2,true),(3,true)]])

theorem splits_private_unit : (layout pairedState pivot).1.1.1 = [[(0,false)]] ∧
    (layout pairedState pivot).2.1 = [[(1,true),(2,false)]] ∧ thin (layout pairedState pivot) = true :=
  by decide +kernel

set_option maxRecDepth 8000 in
theorem learns_binary_boundary : [(1,true),(2,true)] ∈ (reduce (layout pairedState pivot)).1 := by
  decide +kernel

private theorem start : prepare cycle = ([],cycle.map asBlock) := by decide +kernel

private theorem rowData : cycle.all (fun c => decide (Genuine c ∧ literals (asRow c).1 = c)) = true :=
  by decide +kernel

private theorem shape {c : Clause Nat} (h : c ∈ cycle) : Genuine c ∧ literals (asRow c).1 = c :=
  of_decide_eq_true (List.all_eq_true.mp rowData c h)

private theorem paired : cycle.all (fun c => cycle.all (fun d => decide (c = d ∨ LinearMeet c d))) = true :=
  by decide +kernel

private theorem pins : TwoPins (prepare cycle) := by
  intro b hb d hd x y a
  rw [start] at hb hd
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
  obtain ⟨gc,sourceC⟩ := shape hc
  obtain ⟨ge,sourceE⟩ := shape he
  have join : c = e ∨ LinearMeet c e :=
    of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp paired c hc) e he)
  have patch : ∃ t : Assignment, t x = a x ∧ t y = a y ∧ c.eval t = true ∧ e.eval t = true := by
    rcases join with rfl | meet
    · exact Feedback.Pairwise.equal_pair_completes gc x y a
    · exact Feedback.Pairwise.linear_pair_completes gc ge meet x y a
  obtain ⟨t,hx,hy,first,second⟩ := patch
  refine ⟨t,hx,hy,(singleton_model (asRow c) t).mpr ?_,(singleton_model (asRow e) t).mpr ?_⟩
  · rwa [sourceC]
  · rwa [sourceE]

private theorem singleton : SingletonBank (prepare cycle) := by
  intro b hb
  rw [start] at hb
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
  obtain ⟨genuine,source⟩ := shape hc
  refine ⟨asRow c,rfl,?_⟩
  have nd : (Feedback.Pairwise.namesOf (literals (asRow c).1)).Nodup := source.symm ▸ genuine.2
  simpa [literals,ThreeDistinct,not_or,and_assoc] using nd

theorem pair_keeps_cycle : (Feedback.Pairwise.residual (prepare cycle)).2.length = 4 := by
  let s := prepare cycle
  have base (a : Assignment) : s.1.eval a = true := by simp [s,start]
  have checked : CheckedInput (prepare cycle) := load_checked _
  rw [Feedback.Pairwise.twoPins_singleton_residual checked pins singleton base,start]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundary_removes_cycle : (close (prepare cycle)).2 = [] := by decide +kernel

private theorem cycle_sat : cycle ∈ ThreeSAT := by
  rw [ThreeSAT,Set.mem_ofPred_eq]
  exact ⟨by decide,fun _ => true,by decide +kernel⟩

theorem cycle_decided : attempt 0 cycle = some true := by
  have patched : ∃ a, Holds (prepare cycle) a := by
    have yes := (BinaryFrameMonomials.SharedProjection.SelectorConflicts.legalize_exact cycle).mpr cycle_sat
    exact (exists_congr (prepare_exact cycle)).mpr yes
  have finishEmpty {s : State} (valid : CheckedInput s) (gone : (close s).2 = []) (yes : ∃ a, Holds s a) :
      finish 0 (close s) = some true := by
    have steps := rounds_exact valid s.2.length
    have checked : CheckedInput (close s) := steps.1
    obtain ⟨a,model⟩ := steps.2.mpr yes
    have satisfiable : TwoSAT.solve (close s).1 = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
      (mem_TwoSAT.mpr ⟨checked.1,a,model.1⟩)
    have words : decideWords (close s) = true := (words_exact checked).mpr ⟨a,model⟩
    rw [finish,ite_eq_left satisfiable,show (close s).2.length = 0 by rw [gone]; rfl]
    simp only [le_refl,ite_true,words]
  exact finishEmpty (load_checked _) boundary_removes_cycle patched

theorem cycle_separates : Feedback.Pairwise.attempt 0 cycle = none ∧ attempt 0 cycle = some true := by
  have noDecision (s : State) (valid : CheckedInput s) (patch : TwoPins s)
      (base : ∀ a : Assignment, s.1.eval a = true) (four : (Feedback.Pairwise.residual s).2.length = 4) :
      Feedback.Pairwise.finishPair 0 s = none := by
    have live : TwoSAT.solve (Feedback.Pairwise.residual s).1 = true :=
      (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨Feedback.Pairwise.train_binary s,
        fun _ => false,Feedback.Pairwise.twoPins_train_taut valid patch base _⟩)
    have many : ¬ (Feedback.Pairwise.residual s).2.length ≤ 2 := by simp [four]
    rw [Feedback.Pairwise.finishPair,ite_eq_right many,finish,ite_eq_left live,four]
    rfl
  have checked : CheckedInput (prepare cycle) := load_checked _
  have base (a : Assignment) : (prepare cycle).1.eval a = true := by simp [start]
  exact ⟨noDecision (prepare cycle) checked pins base pair_keeps_cycle,cycle_decided⟩

set_option maxRecDepth 8000 in
theorem fano_no_cut : pick (prepare CanonicalResidual.NAE.fano) = none := by decide +kernel

theorem fano_both_stall : (close (prepare CanonicalResidual.NAE.fano)).2.length = 14 ∧
    ¬ CanonicalResidual.NAE.fano.Satisfiable := by
  have fixed : step (prepare CanonicalResidual.NAE.fano) = prepare CanonicalResidual.NAE.fano := by
    simp [step,fano_no_cut]
  rw [close,Function.iterate_fixed fixed]
  exact ⟨by decide +kernel,Feedback.Pairwise.Fano.unsat_stalled.1⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.Examples
