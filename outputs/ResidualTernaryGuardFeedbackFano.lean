import ResidualTernaryGuardFeedback
import ResidualTernarySharedGuardExamples

/-! Replay the Fano obstruction using only short pair implications, then join the two pins. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.Fano

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE (fano)

private def block (i : Nat) : Block := Batch.DistinctPrefix.single (tripleOf (fano[i]?.getD []))

set_option maxRecDepth 8000 in
private theorem start : prepare fano = ([],(List.range 14).map block) := by decide +kernel

private def startState : State := (initial (prepare fano),(prepare fano).2)

private theorem startState_eq : startState = prepare fano := by
  unfold startState initial
  rw [start]
  simp

private theorem guard_seen : 1 ∈ guards (prepare fano) := by decide +kernel

private theorem checked : CheckedInput startState := startState_eq.symm ▸ load_checked _

private theorem block_mem {i : Nat} (hi : i < 14) : block i ∈ startState.2 := by
  rw [startState_eq,start]
  exact List.mem_map_of_mem (List.mem_range.mpr hi)

private theorem guard_unit (p : Bool) : [(1,p)] ∈ closed startState 1 p :=
  Feedback.Pairwise.train_includes _ (pin_checked checked 1 p).1 List.mem_cons_self

private theorem derive (p : Bool) {r : Clause Nat} (base : Form) (earlier : base ⊆ closed startState 1 p)
    (i j : Nat) (hi : i < 14) (hj : j < 14) (admitted : r ∈ Feedback.catalog (pin startState 1 p))
    (certificate : JointPhaseHull.common (Feedback.Pairwise.four base (block i) (block j)) r = true) :
    r ∈ closed startState 1 p := by
  have valid := pin_checked checked 1 p
  have wf : SemanticJointPivot.Binary base :=
    fun c hc => Feedback.Pairwise.train_binary (pin startState 1 p) c (earlier hc)
  have first : block i ∈ (pin startState 1 p).2 := block_mem hi
  have second : block j ∈ (pin startState 1 p).2 := block_mem hj
  apply Feedback.Pairwise.train_consequence valid first second admitted
  intro a frame left right
  exact (Feedback.Pairwise.panel_exact wf (valid.2 _ first) (valid.2 _ second) r).mp certificate a
    ((CNF.eval_eq_true_iff ..).mpr fun c hc => (CNF.eval_eq_true_iff ..).mp frame c (earlier hc)) left right

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
private theorem empty_pins (p : Bool) : ([] : Clause Nat) ∈ closed startState 1 p := by
  cases p
  ·
    have h1 : [(4,true),(5,true)] ∈ closed startState 1 false :=
      derive false (r := [(4,true),(5,true)]) [[(1,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit false)
        1 2 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h2 : [(6,true),(7,true)] ∈ closed startState 1 false :=
      derive false (r := [(6,true),(7,true)]) [[(1,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit false)
        1 4 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h3 : [(4,true),(7,true)] ∈ closed startState 1 false :=
      derive false (r := [(4,true),(7,true)]) [[(1,false)],[(4,true),(5,true)],[(6,true),(7,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h1,h2⟩)
        10 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h4 : [(5,true),(6,true)] ∈ closed startState 1 false :=
      derive false (r := [(5,true),(6,true)]) [[(1,false)],[(4,true),(5,true)],[(6,true),(7,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h1,h2⟩)
        11 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h5 : [(2,false)] ∈ closed startState 1 false :=
      derive false (r := [(2,false)]) [[(1,false)],[(4,true),(5,true)],[(6,true),(7,true)],[(4,true),(7,true)],[(5,true),(6,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h1,h2,h3,h4⟩)
        7 9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h6 : [(2,true),(3,true)] ∈ closed startState 1 false :=
      derive false (r := [(2,true),(3,true)]) [[(1,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit false)
        1 0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h7 : [(2,true),(4,true)] ∈ closed startState 1 false :=
      derive false (r := [(2,true),(4,true)]) [[(1,false)],[(2,true),(3,true)],[(4,true),(5,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h6,h1⟩)
        6 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h8 : [(2,true),(7,true)] ∈ closed startState 1 false :=
      derive false (r := [(2,true),(7,true)]) [[(1,false)],[(2,true),(3,true)],[(6,true),(7,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h6,h2⟩)
        8 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h9 : [(2,true)] ∈ closed startState 1 false :=
      derive false (r := [(2,true)]) [[(1,false)],[(2,true),(4,true)],[(2,true),(7,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h7,h8⟩)
        0 11 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    exact
      derive false (r := []) [[(1,false)],[(2,false)],[(2,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit false,h5,h9⟩)
        1 1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  ·
    have h1 : [(4,false),(5,false)] ∈ closed startState 1 true :=
      derive true (r := [(4,false),(5,false)]) [[(1,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit true)
        0 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h2 : [(6,false),(7,false)] ∈ closed startState 1 true :=
      derive true (r := [(6,false),(7,false)]) [[(1,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit true)
        0 5 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h3 : [(4,false),(7,false)] ∈ closed startState 1 true :=
      derive true (r := [(4,false),(7,false)]) [[(1,true)],[(4,false),(5,false)],[(6,false),(7,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h1,h2⟩)
        11 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h4 : [(5,false),(6,false)] ∈ closed startState 1 true :=
      derive true (r := [(5,false),(6,false)]) [[(1,true)],[(4,false),(5,false)],[(6,false),(7,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h1,h2⟩)
        10 13 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h5 : [(2,true)] ∈ closed startState 1 true :=
      derive true (r := [(2,true)]) [[(1,true)],[(4,false),(5,false)],[(6,false),(7,false)],[(4,false),(7,false)],[(5,false),(6,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h1,h2,h3,h4⟩)
        6 8 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h6 : [(2,false),(3,false)] ∈ closed startState 1 true :=
      derive true (r := [(2,false),(3,false)]) [[(1,true)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using guard_unit true)
        0 1 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h7 : [(2,false),(4,false)] ∈ closed startState 1 true :=
      derive true (r := [(2,false),(4,false)]) [[(1,true)],[(2,false),(3,false)],[(4,false),(5,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h6,h1⟩)
        7 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h8 : [(2,false),(7,false)] ∈ closed startState 1 true :=
      derive true (r := [(2,false),(7,false)]) [[(1,true)],[(2,false),(3,false)],[(6,false),(7,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h6,h2⟩)
        9 12 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    have h9 : [(2,false)] ∈ closed startState 1 true :=
      derive true (r := [(2,false)]) [[(1,true)],[(2,false),(4,false)],[(2,false),(7,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h7,h8⟩)
        1 10 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    exact
      derive true (r := []) [[(1,true)],[(2,true)],[(2,false)]] (by
        simpa only [List.cons_subset,List.nil_subset, and_true] using ⟨guard_unit true,h5,h9⟩)
        0 0 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem pin_refutes (p : Bool) : TwoSAT.solve (closed startState 1 p) = false := by
  apply Bool.eq_false_of_not_eq_true
  intro claims
  obtain ⟨_,a,yes⟩ := mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp claims)
  have impossible := (CNF.eval_eq_true_iff ..).mp yes [] (empty_pins p)
  simp at impossible

theorem first_round_refutes : ([] : Clause Nat) ∈ rounds (prepare fano) 1 := by
  have inside : ([] : Clause Nat) ∈ (plan (prepare fano)).1.1 :=
    (BinaryCoreSummary.catalog_spec _ _).mpr (by simp)
  apply first_learns inside guard_seen
  change agrees (report startState 1) [] = true
  simp [agrees,report,support,armResult,pin_refutes]

theorem decides : attempt fano = some false := by
  have enough : 1 ≤ (plan (prepare fano)).1.1.length := by rw [catalog_budget]; omega
  have void : ([] : Clause Nat) ∈ close (prepare fano) := (rounds_mono _ enough).subset first_round_refutes
  have dead : TwoSAT.solve (close (prepare fano)) = false := by
    apply Bool.eq_false_of_not_eq_true
    intro claims
    obtain ⟨_,a,yes⟩ := mem_TwoSAT.mp ((TwoSAT.solve_eq_true_iff_mem _).mp claims)
    have impossible := (CNF.eval_eq_true_iff ..).mp yes [] void
    simp at impossible
  simp [attempt,finish,learned,dead]

theorem separates : Feedback.Pairwise.attempt 0 fano = none ∧ SharedGuard.attempt fano = none ∧
    attempt fano = some false :=
  ⟨Feedback.Pairwise.Fano.stalled.2,SharedGuard.Fano.remains.1,decides⟩

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.Fano
