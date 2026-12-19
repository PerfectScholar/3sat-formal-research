import ResidualTernaryControlFeedbackEntry
import ResidualTernaryControlEliminationExamples

namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Examples

open Cslib.Logic.PL Cslib.Complexity Cslib.BitString
open SemanticJointPivot (Binary)

private def base : CNF Nat := [[(3,false),(1,true)]]

private def leftRow : Row := (((2,false),(1,false),(0,true)),(1,false))

private def rightA : Row := (((3,true),(2,false),(1,true)),(2,false))

private def rightB : Row := (((3,true),(2,false),(0,true)),(2,false))

private def baseRow : Row := (((1,true),(3,false),(1,true)),(0,false))

private def baseBlock : Block := blockFor [baseRow] 0

private def leftBlock : Block := blockFor [leftRow] 1

private def rightBlock : Block := blockFor [rightA,rightB] 2

def cross : CNF Nat :=
  [[(1,true),(3,false)],literals leftRow.1,literals rightA.1,literals rightB.1]

private theorem start : prepare cross = (base,[baseBlock,leftBlock,rightBlock]) := by decide +kernel

private theorem base_eval (a : Assignment) : base.eval a = true ↔ a 1 = true ∨ a 3 = false := by
  simp [base,CNF.eval_cons,Clause.eval_cons,Literal.eval,or_comm]

private theorem base_model (a : Assignment) : Model baseBlock a ↔ base.eval a = true := by
  change Model (blockFor [baseRow] baseRow.2.1) a ↔ _
  rw [singleton_model,base_eval]
  simp [baseRow,literals,Clause.eval_cons,Literal.eval]
  tauto

private theorem left_model (a : Assignment) : Model leftBlock a ↔ a 2 = false ∨ a 1 = false ∨ a 0 = true := by
  change Model (blockFor [leftRow] leftRow.2.1) a ↔ _
  rw [singleton_model]
  simp [leftRow,literals,Clause.eval_cons,Literal.eval]

private theorem right_model (a : Assignment) :
    Model rightBlock a ↔ (a 3 = true ∨ a 2 = false ∨ a 1 = true) ∧
      (a 3 = true ∨ a 2 = false ∨ a 0 = true) := by
  have rows : groupRows [rightA,rightB] 2 = [rightA,rightB] := rfl
  rw [rightBlock,Model,blockFor,rows,specialize_exact,specialize_exact]
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  cases hx : a 0 <;> cases hy : a 1 <;> cases hz : a 2 <;> cases hw : a 3 <;>
    simp [rightA,rightB,allowed,value,Literal.eval,hx,hy,hz,hw]

private theorem no_binary_summary {f : CNF Nat} {b : Block} {a c d : Assignment}
    (ha : f.eval a = true ∧ Model b a) (hc : f.eval c = true ∧ Model b c)
    (hd : f.eval d = true ∧ Model b d)
    (bad : ¬ (f.eval (median a c d) = true ∧ Model b (median a c d))) : summary f b = none := by
  cases result : summary f b with
  | none => rfl
  | some g =>
    exfalso
    have hull := (isPolymorphism_majority_iff _).mp (CNF.isPolymorphism_majority (summary_binary result))
    have face := hull a ((summary_exact result a).mpr ha) c ((summary_exact result c).mpr hc)
      d ((summary_exact result d).mpr hd)
    exact bad ((summary_exact result _).mp face)

private def word (a b c d : Bool) : Assignment := fun v => ([a,b,c,d] : List Bool).getD v false

private theorem old_left {f : CNF Nat} (same : ∀ a : Assignment, f.eval a = true ↔ base.eval a = true) :
    summary f leftBlock = none := by
  let a := word false true false false
  let b := word false false true false
  let c := word true true true false
  have equiv (x : Assignment) :
      f.eval x = true ∧ Model leftBlock x ↔ base.eval x = true ∧ Model leftBlock x :=
    and_congr (same x) Iff.rfl
  exact no_binary_summary (a := a) (c := b) (d := c)
    ((equiv a).mpr (by rw [left_model]; decide +kernel)) ((equiv b).mpr (by rw [left_model]; decide +kernel))
    ((equiv c).mpr (by rw [left_model]; decide +kernel)) (fun h => (by rw [left_model]; decide +kernel :
      ¬ (base.eval (median a b c) = true ∧ Model leftBlock (median a b c))) ((equiv _).mp h))

private theorem old_right {f : CNF Nat} (same : ∀ a : Assignment, f.eval a = true ↔ base.eval a = true) :
    summary f rightBlock = none := by
  let a := word false false false false
  let b := word true true true false
  let c := word false true true true
  have equiv (x : Assignment) :
      f.eval x = true ∧ Model rightBlock x ↔ base.eval x = true ∧ Model rightBlock x :=
    and_congr (same x) Iff.rfl
  exact no_binary_summary (a := a) (c := b) (d := c)
    ((equiv a).mpr (by rw [right_model]; decide +kernel)) ((equiv b).mpr (by rw [right_model]; decide +kernel))
    ((equiv c).mpr (by rw [right_model]; decide +kernel)) (fun h => (by rw [right_model]; decide +kernel :
      ¬ (base.eval (median a b c) = true ∧ Model rightBlock (median a b c))) ((equiv _).mp h))

theorem old_stalls : (close (prepare cross)).2 = [leftBlock,rightBlock] := by
  have valid : CheckedInput (prepare cross) := load_checked _
  rw [start] at valid
  have used : baseBlock ∈ ([baseBlock,leftBlock,rightBlock] : List Block) := by simp
  have width := valid.2 baseBlock used
  have ok := summary_complete valid.1 width.1 width.2 valid.1 (fun a =>
    ⟨fun h => ⟨h,(base_model a).mpr h⟩,And.left⟩)
  have stepExists : ∃ g, summary base baseBlock = some g := by
    cases h : summary base baseBlock with
    | none => simp [h] at ok
    | some g => exact ⟨g,rfl⟩
  obtain ⟨g,success⟩ := stepExists
  have same (a : Assignment) : g.eval a = true ↔ base.eval a = true := by
    rw [summary_exact success,base_model]
    simp
  have pickBase : pick (base,[baseBlock,leftBlock,rightBlock]) = some baseBlock := by simp [pick,success]
  have apartL : leftBlock ≠ baseBlock := by decide +kernel
  have apartR : rightBlock ≠ baseBlock := by decide +kernel
  have first : step (base,[baseBlock,leftBlock,rightBlock]) = (g,[leftBlock,rightBlock]) := by
    simp [step,pickBase,applyBlock,success,discard,apartL,apartR]
  have pickNow : pick (g,[leftBlock,rightBlock]) = none := by
    simp [pick,old_left same,old_right same]
  have fixed : step (g,[leftBlock,rightBlock]) = (g,[leftBlock,rightBlock]) := by simp [step,pickNow]
  rw [start,close]
  change ((step^[2+1]) (base,[baseBlock,leftBlock,rightBlock])).2 = _
  rw [Function.iterate_succ_apply,first,Function.iterate_fixed fixed]

private def learned₁ : Clause Nat := [(2,false),(1,true)]
private def learned₂ : Clause Nat := [(2,false),(0,true)]

private theorem learned₁_eval (a : Assignment) : learned₁.eval a = true ↔ a 2 = false ∨ a 1 = true := by
  simp [learned₁,Clause.eval_cons,Literal.eval]

private theorem learned₂_eval (a : Assignment) : learned₂.eval a = true ↔ a 2 = false ∨ a 0 = true := by
  simp [learned₂,Clause.eval_cons,Literal.eval]

set_option maxHeartbeats 1200000 in
theorem learns_both : learned₁ ∈ train (prepare cross) ∧ learned₂ ∈ train (prepare cross) := by
  let s := prepare cross
  have valid : CheckedInput s := load_checked _
  have left : leftBlock ∈ s.2 := by simp [s,start]
  have right : rightBlock ∈ s.2 := by simp [s,start]
  have lex1 : learned₁ ∈ catalog s := by rw [show s = _ from start]; decide +kernel
  have lex2 : learned₂ ∈ catalog s := by rw [show s = _ from start]; decide +kernel
  have first : learned₁ ∈ train s := by
    apply train_consequence (s := s) (b := rightBlock) valid right lex1
    intro a frame localModel
    have was : base.eval a = true := by
      have includes := train_includes s valid.1
      rw [show s = _ from start] at includes
      exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp frame r (includes hr)
    have h₁ := (base_eval a).mp was
    have h₂ := ((right_model a).mp localModel).1
    apply (learned₁_eval a).mpr
    cases h : a 3 <;> simp_all
  refine ⟨first,train_consequence (s := s) (b := leftBlock) valid left lex2 ?_⟩
  intro a frame localModel
  have h₁ := (learned₁_eval a).mp ((CNF.eval_eq_true_iff ..).mp frame learned₁ first)
  have h₂ := (left_model a).mp localModel
  apply (learned₂_eval a).mpr
  cases h : a 1 <;> simp_all

private theorem no_residue (s : State) (all : ∀ b ∈ s.2, covered (train s) b = true) :
    (residual s).2 = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro b hb
  simp [all b hb]

set_option maxHeartbeats 1200000 in
theorem feedback_empties : (residual (prepare cross)).2 = [] := by
  let s := prepare cross
  have valid : CheckedInput s := load_checked _
  have hBase (a : Assignment) (frame : (train s).eval a = true) : base.eval a = true := by
    have includes := train_includes s valid.1
    rw [show s = _ from start] at includes
    exact (CNF.eval_eq_true_iff ..).mpr fun r hr => (CNF.eval_eq_true_iff ..).mp frame r (includes hr)
  have first : learned₁ ∈ train s := learns_both.1
  have second : learned₂ ∈ train s := learns_both.2
  have h1 (a : Assignment) (frame : (train s).eval a = true) : a 2 = false ∨ a 1 = true :=
    (learned₁_eval a).mp ((CNF.eval_eq_true_iff ..).mp frame learned₁ first)
  have h2 (a : Assignment) (frame : (train s).eval a = true) : a 2 = false ∨ a 0 = true :=
    (learned₂_eval a).mp ((CNF.eval_eq_true_iff ..).mp frame learned₂ second)
  have once : covered (train s) baseBlock = true := (covered_exact (train_binary s) _).mpr
    fun a yes => (base_model a).mpr (hBase a yes)
  have twice : covered (train s) leftBlock = true := (covered_exact (train_binary s) _).mpr
    fun a yes => (left_model a).mpr ((h2 a yes).elim Or.inl (fun h => Or.inr (Or.inr h)))
  have thrice : covered (train s) rightBlock = true := (covered_exact (train_binary s) _).mpr
    fun a yes => (right_model a).mpr ⟨Or.inr (h1 a yes),Or.inr (h2 a yes)⟩
  have bank : s.2 = [baseBlock,leftBlock,rightBlock] := congrArg Prod.snd start
  exact no_residue s (by
    intro b hb
    rw [bank] at hb
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact once
    · exact twice
    · exact thrice)

theorem raw_improves :
    Elimination.attempt 0 cross = none ∧ attempt 0 cross = some true := by
  let s := prepare cross
  have valid : CheckedInput s := load_checked _
  have sat : Holds s (fun _ => false) := (prepare_exact cross _).mpr (by decide +kernel)
  have closed : Holds (close s) (fun _ => false) := (reach_holds (rounds_reach s s.2.length) _).mpr sat
  have closedFrame : TwoSAT.solve (close s).1 = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    (mem_TwoSAT.mpr ⟨(close_checked valid).1,_,closed.1⟩)
  have empty : (residual s).2 = [] := feedback_empties
  have trained : Holds (residual s) (fun _ => false) := (residual_exact s valid _).mpr sat
  have nextFrame : TwoSAT.solve (residual s).1 = true := (TwoSAT.solve_eq_true_iff_mem _).mpr
    (mem_TwoSAT.mpr ⟨(residual_checked valid).1,_,trained.1⟩)
  have answer := (words_exact (residual_checked valid)).mpr ⟨_,trained⟩
  constructor
  · change finish 0 (close s) = none
    rw [finish,ite_eq_left closedFrame,show (close s).2 = _ from old_stalls]
    simp
  · change finish 0 (residual s) = some true
    simp [finish,nextFrame,empty,answer]

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Feedback.Examples
