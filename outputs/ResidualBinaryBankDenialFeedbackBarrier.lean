import ResidualBinaryBankDenialFeedbackDecision
import ResidualPhaseK33Parity

namespace CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Barrier

open Cslib.Logic.PL Cslib.Complexity
open PairProjection (Input outsideRows localProjection phase)
open SignedPropagationSubstitution (tautology)

set_option maxHeartbeats 2200000
set_option maxRecDepth 16000

abbrev formula := ProjectionWidth.K33Parity.cnf

private abbrev full : Input := (formula,(9,10))

private def pinnedTrue (q : Clause Nat) (v : Nat) : Bool :=
  q.contains (v,false)

private def pinned (q : Clause Nat) (v : Nat) : Bool := q.any fun l => l.1 == v

private def endpoints (v : ProjectionWidth.K33Parity.Vertex) : List Nat := [v.1,v.2.1,v.2.2.1]

private def active (q : Clause Nat) (v : ProjectionWidth.K33Parity.Vertex) : Bool :=
  (endpoints v).any (pinned q)

private def freeEdge (q : Clause Nat) (v : ProjectionWidth.K33Parity.Vertex) : Option Nat :=
  (endpoints v).find? fun e =>
    !(ProjectionWidth.K33Parity.vertices.any fun w => w != v && (endpoints w).contains e && active q w)

private def needsFlip (q : Clause Nat) (v : ProjectionWidth.K33Parity.Vertex) : Bool :=
  active q v && ((endpoints v).foldl (fun b e => xor b (pinnedTrue q e)) false != v.2.2.2)

private def witness (q : Clause Nat) (e : Nat) : Bool :=
  pinnedTrue q e || (ProjectionWidth.K33Parity.vertices.any fun v => needsFlip q v && freeEdge q v == some e)

private theorem full_scope : outsideRows full = formula := by decide +kernel

theorem width_three_distinct : formula.IsExactThreeDistinct :=
  (EUThreeSAT.syntaxCheck_iff _).mp (by decide +kernel)

private theorem witness_table : (tests formula).all (fun q => tautology q ||
    ((directCore q full ++ denialPins q).eval (witness q))) = true := by
  decide +kernel

private theorem scoped_witness {ends : Nat × Nat} {q : Clause Nat} (tested : q ∈ tests formula)
    (plain : tautology q = false) : (directCore q (formula,ends) ++ denialPins q).Satisfiable := by
  have whole : (directCore q full ++ denialPins q).eval (witness q) = true := by
    simpa only [plain,Bool.false_or] using List.all_eq_true.mp witness_table q tested
  use witness q
  apply (CNF.eval_eq_true_iff ..).mpr
  intro r used
  apply (CNF.eval_eq_true_iff ..).mp whole r
  rcases List.mem_append.mp used with core | pin
  · apply List.mem_append_left
    obtain ⟨premise,inside,reduced⟩ := List.mem_filterMap.mp core
    exact List.mem_filterMap.mpr ⟨premise,by rw [full_scope]; exact (List.mem_filter.mp inside).1,reduced⟩
  · exact List.mem_append_right _ pin

theorem full_denial_model {q : Clause Nat} (tested : q ∈ tests formula)
    (falsifiable : ∃ a : Nat → Bool, q.eval a = false) :
    CNF.Satisfiable (formula.filterMap (reduceRow q) ++ denialPins q) := by
  obtain ⟨a,off⟩ := falsifiable
  have plain : tautology q = false := by
    apply Bool.eq_false_of_not_eq_true
    intro yes
    have on := (SilentPivot.tautology_iff_eval q).mp yes a
    rw [off] at on
    contradiction
  have model := scoped_witness (ends := full.2) tested plain
  unfold directCore at model
  change CNF.Satisfiable ((outsideRows full).filterMap (reduceRow q) ++ denialPins q) at model
  rwa [full_scope] at model

private theorem round_taut (ends : Nat × Nat) (n : Nat) :
    ∀ q ∈ facts (step^[n] (prepare (cache formula) ends)),tautology q = true := by
  induction n with
  | zero =>
    intro q used
    obtain ⟨c,seen⟩ := facts_exact.mp used
    simp [prepare] at seen
  | succ n ih =>
    intro q used
    rw [Function.iterate_succ_apply'] at used
    rcases facts_step.mp used with inherited | ⟨c,listed,failed⟩
    · exact ih q inherited
    · rw [round_keys] at listed
      obtain ⟨tested,body⟩ := prepared_exact (p := (formula,ends)) |>.mp listed
      change c = directCore q (formula,ends) ++ denialPins q at body
      subst c
      cases plain : tautology q
      · obtain ⟨a,model⟩ := scoped_witness (ends := ends) tested plain
        have all : (facts (step^[n] (prepare (cache formula) ends))).eval a = true :=
          (CNF.eval_eq_true_iff ..).mpr fun r hr => (SilentPivot.tautology_iff_eval _).mp (ih r hr) a
        have no := (blocked_exact (conditioned_width (formula,ends) q (round_facts_width (formula,ends) n))).mp failed
        apply (no ⟨a,?_⟩).elim
        rw [CNF.eval_append,Bool.and_eq_true]
        exact ⟨model,all⟩
      · rfl

theorem learned_taut_only (ends : Nat × Nat) :
    ∀ q ∈ learned (cache formula) ends,tautology q = true := round_taut ends _

private def twoPins (ends : Nat × Nat) : Clause Nat := [(ends.1,true),(ends.2,true)]

private theorem local_table : (PairUniversalErase.pairs formula).all (fun ends =>
    (phase (formula,ends) false false).eval (witness (twoPins ends))) = true := by
  decide +kernel

theorem every_scanned_pair_declines (ends : Nat × Nat) (used : ends ∈ PairUniversalErase.pairs formula) :
    decideWith (cache formula) (formula,ends) = none := by
  apply no_decision_of_unsat_with_bank_model width_three_distinct ProjectionWidth.K33Parity.unsatisfiable
  use witness (twoPins ends)
  apply (TernaryTriples.withFrame_model ..).mpr
  constructor
  · exact (CNF.eval_eq_true_iff ..).mpr fun r hr =>
      (SilentPivot.tautology_iff_eval _).mp (learned_taut_only ends r hr) _
  · apply (JointPivot.pool_eval ..).mp
    refine ⟨phase (formula,ends) false false,?_,List.all_eq_true.mp local_table ends used⟩
    simp [JointPivot.pool]

theorem unsatisfiable_but_feedback_scan_declines : ¬ formula.Satisfiable ∧ scan formula (cache formula) = none := by
  exact ⟨ProjectionWidth.K33Parity.unsatisfiable,List.findSome?_eq_none_iff.mpr every_scanned_pair_declines⟩

end CanonicalResidual.BinaryBankHull.LearnedFrame.ScopedDenial.Feedback.Barrier
