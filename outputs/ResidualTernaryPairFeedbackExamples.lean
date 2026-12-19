import ResidualTernaryPairFeedbackEntry
import ResidualTernaryControlFeedbackBarrier

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise.Examples

open Cslib.Logic.PL Cslib.Complexity

private def left : Row := (((0,true),(1,true),(2,true)),(0,false))

private def right : Row := (((1,true),(0,true),(2,false)),(1,false))

private def lBlock : Block := blockFor [left] left.2.1

private def rBlock : Block := blockFor [right] right.2.1

def opposite : CNF Nat := [literals left.1,literals right.1]

private theorem start : prepare opposite = ([],[lBlock,rBlock]) := by decide +kernel

private theorem single : SingletonBank (prepare opposite) := by
  intro b hb
  rw [start] at hb
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl | rfl
  · exact ⟨left,rfl,by simp [ThreeDistinct,left]⟩
  · exact ⟨right,rfl,by simp [ThreeDistinct,right]⟩

private theorem l_eval (a : Assignment) : Model lBlock a ↔ a 0 = true ∨ a 1 = true ∨ a 2 = true := by
  rw [lBlock,singleton_model]
  simp [left,literals,Clause.eval_cons,Literal.eval]

private theorem r_eval (a : Assignment) : Model rBlock a ↔ a 1 = true ∨ a 0 = true ∨ a 2 = false := by
  rw [rBlock,singleton_model]
  simp [right,literals,Clause.eval_cons,Literal.eval]

private def shared : Clause Nat := [(0,true),(1,true)]

private theorem shared_eval (a : Assignment) : shared.eval a = true ↔ a 0 = true ∨ a 1 = true := by
  simp [shared,Clause.eval_cons,Literal.eval]

theorem old_keeps_both : (Feedback.residual (prepare opposite)).2 = [lBlock,rBlock] := by
  have valid : CheckedInput (prepare opposite) := load_checked _
  have taut (a : Assignment) : (prepare opposite).1.eval a = true := by simp [start]
  exact (singleton_residual_bank valid single taut).trans (congrArg Prod.snd start)

theorem learns_shared : shared ∈ train (prepare opposite) := by
  let s := prepare opposite
  have valid : CheckedInput s := load_checked _
  have hl : lBlock ∈ s.2 := by simp [s,start]
  have hr : rBlock ∈ s.2 := by simp [s,start]
  have inCatalog : shared ∈ catalog s := by rw [show s = _ from start]; decide +kernel
  apply train_consequence (s := s) (b := lBlock) (c := rBlock) valid hl hr inCatalog
  intro a _ x y
  have l := (l_eval a).mp x
  have r := (r_eval a).mp y
  apply (shared_eval a).mpr
  cases h : a 2 <;> simp_all [or_comm]

private theorem no_residue (s : State) (all : ∀ b ∈ s.2, covered (train s) b = true) :
    (residual s).2 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro b hb
  simp [all b hb]

theorem pair_removes_both : (residual (prepare opposite)).2 = [] := by
  let s := prepare opposite
  have h (a : Assignment) (frame : (train s).eval a = true) : a 0 = true ∨ a 1 = true :=
    (shared_eval a).mp ((CNF.eval_eq_true_iff ..).mp frame shared learns_shared)
  have l : covered (train s) lBlock = true := (covered_exact (train_binary s) _).mpr
    fun a yes => (l_eval a).mpr ((h a yes).elim Or.inl (fun x => Or.inr (Or.inl x)))
  have r : covered (train s) rBlock = true := (covered_exact (train_binary s) _).mpr
    fun a yes => (r_eval a).mpr ((h a yes).elim (fun x => Or.inr (Or.inl x)) Or.inl)
  exact no_residue s (by
    intro b hb
    have bank : s.2 = [lBlock,rBlock] := congrArg Prod.snd start
    rw [bank] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl
    · exact l
    · exact r)

theorem raw_improves : Feedback.attempt 0 opposite = none ∧ attempt 0 opposite = some true := by
  let s := prepare opposite
  have valid : CheckedInput s := load_checked _
  have sat : Holds s (fun _ => true) := (prepare_exact opposite _).mpr (by decide +kernel)
  have oldModel : Holds (Feedback.residual s) (fun _ => true) := (Feedback.residual_exact s valid _).mpr sat
  have oldFrame : TwoSAT.solve (Feedback.residual s).1 = true :=
    (TwoSAT.solve_eq_true_iff_mem _).mpr (mem_TwoSAT.mpr ⟨(Feedback.residual_checked valid).1,_,oldModel.1⟩)
  have empty : (residual s).2 = [] := pair_removes_both
  have fits : (residual s).2.length ≤ 2 := by rw [empty]; simp
  have newFrame := (small_binary_core valid fits).mpr ⟨_,sat⟩
  constructor
  · change finish 0 (Feedback.residual s) = none
    rw [finish,ite_eq_left oldFrame,show (Feedback.residual s).2 = _ from old_keeps_both]
    simp
  · have selected (q : State) (few : (residual q).2.length ≤ 2)
        (solved : TwoSAT.solve (train q) = true) : finishPair 0 q = some true := by
      rw [finishPair,ite_eq_left few]
      exact congrArg some solved
    exact selected s fits newFrame

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Pairwise.Examples
