import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePrivatePeelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration OneSidedObjective TwoArmObjective Cslib Cslib.Logic.PL Cslib.Complexity
set_option maxHeartbeats 4000000

def aggregateRelationStep : ParityFeedbackState→ParityFeedbackState
  | .inl b=>.inl b
  | .inr e=>(aggregatePeeledDecide e).elim (relationFeedbackStep (Sum.inr e)) Sum.inl

def aggregateRelationRun (e : Energy) : ParityFeedbackState :=
  aggregateRelationStep^[fuel e+1] (Sum.inr e)

theorem aggregate_relation_step_exact (s : ParityFeedbackState) :
    parityStateFeasible (aggregateRelationStep s)↔parityStateFeasible s := by
  cases s with
  | inl b => rfl
  | inr e =>
    cases h : aggregatePeeledDecide e with
    | none => simpa [aggregateRelationStep,h] using relation_feedback_step_exact (Sum.inr e)
    | some b => simpa [aggregateRelationStep,h,parityStateFeasible] using aggregate_peeled_decide_exact h

theorem aggregate_relation_step_progress (s : ParityFeedbackState) :
    aggregateRelationStep s=s∨parityFeedbackRank (aggregateRelationStep s)<parityFeedbackRank s := by
  cases s with
  | inl b => exact Or.inl rfl
  | inr e =>
    cases h : aggregatePeeledDecide e with
    | none => simpa [aggregateRelationStep,h] using relation_feedback_step_progress (Sum.inr e)
    | some b => simp [aggregateRelationStep,h,parityFeedbackRank]

theorem aggregate_relation_iterate_exact (s : ParityFeedbackState) (k : Nat) :
    parityStateFeasible (aggregateRelationStep^[k] s)↔parityStateFeasible s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',aggregate_relation_step_exact,ih]

theorem aggregate_relation_fixed (s : ParityFeedbackState) (k : Nat) (bound : parityFeedbackRank s≤k) :
    aggregateRelationStep (aggregateRelationStep^[k] s)=aggregateRelationStep^[k] s := by
  induction k generalizing s with
  | zero =>
    rcases aggregate_relation_step_progress s with same|short
    · exact same
    · omega
  | succ k ih =>
    rcases aggregate_relation_step_progress s with same|short
    · simpa only [Function.iterate_fixed same] using same
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem aggregate_relation_run_exact (e : Energy) :
    parityStateFeasible (aggregateRelationRun e)↔Feasible e :=
  aggregate_relation_iterate_exact (Sum.inr e) _

theorem aggregate_relation_run_fixed (e : Energy) :
    aggregateRelationStep (aggregateRelationRun e)=aggregateRelationRun e :=
  aggregate_relation_fixed _ _ le_rfl

theorem aggregate_relation_step_pending {s : ParityFeedbackState} {r : Energy}
    (hit : aggregateRelationStep s=Sum.inr r) :
    ∃ e, s=Sum.inr e ∧ aggregatePeeledDecide e=none ∧ relationFeedbackStep s=Sum.inr r := by
  cases s with
  | inl b => simp [aggregateRelationStep] at hit
  | inr e =>
    cases h : aggregatePeeledDecide e with
    | some b => simp [aggregateRelationStep,h] at hit
    | none => exact ⟨e,rfl,h,by simpa [aggregateRelationStep,h] using hit⟩

theorem aggregate_relation_iterate_pending (e : Energy) (k : Nat) {r : Energy}
    (hit : aggregateRelationStep^[k] (Sum.inr e)=Sum.inr r) :
    relationFeedbackStep^[k] (Sum.inr e)=Sum.inr r := by
  induction k generalizing r with
  | zero => exact hit
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hit ⊢
    obtain ⟨q,prev,_,next⟩ := aggregate_relation_step_pending hit
    rw [ih prev]
    simpa [prev] using next

theorem aggregate_relation_iterate_resources (e : Energy) (k : Nat) {r : Energy}
    (hit : aggregateRelationStep^[k] (Sum.inr e)=Sum.inr r) :
    Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 :=
  relation_feedback_iterate_resources e k (aggregate_relation_iterate_pending e k hit)

theorem aggregate_relation_unresolved {e r : Energy} (hit : aggregateRelationRun e=Sum.inr r) :
    aggregatePeeledDecide r=none ∧
      parityFeedbackStep (Sum.inr r)=Sum.inr r ∧ anchorFeedbackBatch r=Sum.inr r := by
  have fixed := aggregate_relation_run_fixed e
  rw [hit] at fixed
  obtain ⟨q,same,off,_⟩ := aggregate_relation_step_pending fixed
  have eq : r=q := Sum.inr.inj same
  subst q
  have previous : relationFeedbackRun e=Sum.inr r :=
    aggregate_relation_iterate_pending e _ hit
  exact ⟨off,(relation_feedback_unresolved_fixed previous).1,(relation_feedback_unresolved_fixed previous).2⟩

def aggregateResidualFallback (r : Energy) : Option Bool :=
  (activatedBooleanDecide r).orElse fun _=>feedbackModelDecide (activateEnergy r,0)

theorem aggregate_residual_fallback_exact {r : Energy} {b : Bool} (hit : aggregateResidualFallback r=some b) :
    b=true↔Feasible r := by
  cases h : activatedBooleanDecide r with
  | some c => exact activated_boolean_decide_exact (show activatedBooleanDecide r=some b from by
      simpa [aggregateResidualFallback,h] using hit)
  | none =>
    have reply : feedbackModelDecide (activateEnergy r,0)=some b := by
      simpa [aggregateResidualFallback,h] using hit
    exact (feedback_model_decide_exact reply).trans (activated_negative_iff r)

def aggregateUnifiedDecide (e : Energy) : Option Bool :=
  match aggregateRelationRun e with
  | .inl b=>some b
  | .inr r=>(aggregateResidualFallback r).orElse fun _=>activatedBooleanDecide e

theorem aggregate_unified_decide_exact {e : Energy} {b : Bool} (hit : aggregateUnifiedDecide e=some b) :
    b=true↔Feasible e := by
  have read := aggregate_relation_run_exact e
  cases h : aggregateRelationRun e with
  | inl c =>
    have same : c=b := by simpa [aggregateUnifiedDecide,h] using hit
    simpa [h,same,parityStateFeasible] using read
  | inr r =>
    have exact' : Feasible r↔Feasible e := by simpa [h,parityStateFeasible] using read
    cases answer : aggregateResidualFallback r with
    | some c =>
      have yes : aggregateResidualFallback r=some b := by simpa [aggregateUnifiedDecide,h,answer] using hit
      exact (aggregate_residual_fallback_exact yes).trans exact'
    | none => exact activated_boolean_decide_exact (show activatedBooleanDecide e=some b from by
        simpa [aggregateUnifiedDecide,h,answer] using hit)

theorem aggregate_unified_preserves_relation {e : Energy} {b : Bool} (hit : relationFeedbackSolve e=some b) :
    aggregateUnifiedDecide e=some b := by
  cases h : aggregateRelationRun e with
  | inl c =>
    have yes : aggregateUnifiedDecide e=some c := by simp [aggregateUnifiedDecide,h]
    have same : c=b := Bool.eq_iff_iff.mpr ((aggregate_unified_decide_exact yes).trans
      (relation_feedback_solve_exact hit).symm)
    simpa [same] using yes
  | inr r =>
    have prev : relationFeedbackRun e=Sum.inr r := aggregate_relation_iterate_pending e _ h
    simp [relationFeedbackSolve,parityFeedbackAnswer,prev] at hit

theorem aggregate_unified_preserves_activated {e : Energy} {b : Bool} (hit : activatedBooleanDecide e=some b) :
    aggregateUnifiedDecide e=some b := by
  have available : ∃ c,aggregateUnifiedDecide e=some c := by
    cases h : aggregateRelationRun e with
    | inl c => exact ⟨c,by simp [aggregateUnifiedDecide,h]⟩
    | inr r =>
      cases answer : aggregateResidualFallback r with
      | some c => exact ⟨c,by simp [aggregateUnifiedDecide,h,answer]⟩
      | none => exact ⟨b,by simp [aggregateUnifiedDecide,h,answer,hit]⟩
  obtain ⟨c,yes⟩ := available
  have same : c=b := Bool.eq_iff_iff.mpr ((aggregate_unified_decide_exact yes).trans
    (activated_boolean_decide_exact hit).symm)
  exact same ▸ yes

theorem aggregate_unified_preserves_aggregate {e : Energy} {b : Bool} (hit : aggregatePeeledDecide e=some b) :
    aggregateUnifiedDecide e=some b := by
  have first : aggregateRelationStep (Sum.inr e)=Sum.inl b := by simp [aggregateRelationStep,hit]
  have stays : aggregateRelationStep (Sum.inl b)=Sum.inl b := rfl
  have run : aggregateRelationRun e=Sum.inl b := by
    rw [aggregateRelationRun,Function.iterate_succ_apply,first,Function.iterate_fixed stays]
  simp [aggregateUnifiedDecide,run]

theorem aggregate_unified_unresolved {e : Energy} (hit : aggregateUnifiedDecide e=none) :
    ∃ r, aggregateRelationRun e=Sum.inr r ∧ (Feasible r↔Feasible e) ∧
      aggregatePeeledDecide r=none ∧
      parityFeedbackStep (Sum.inr r)=Sum.inr r ∧ anchorFeedbackBatch r=Sum.inr r ∧
      aggregateResidualFallback r=none ∧ activatedBooleanDecide e=none := by
  cases h : aggregateRelationRun e with
  | inl b => simp [aggregateUnifiedDecide,h] at hit
  | inr r =>
    have read : Feasible r↔Feasible e := by
      simpa [h,parityStateFeasible] using aggregate_relation_run_exact e
    obtain ⟨off,parity,anchor⟩ := aggregate_relation_unresolved h
    cases answer : aggregateResidualFallback r with
    | some b => simp [aggregateUnifiedDecide,h,answer] at hit
    | none => exact ⟨r,rfl,read,off,parity,anchor,answer,by simpa [aggregateUnifiedDecide,h,answer] using hit⟩

#print axioms aggregate_relation_run_exact
#print axioms aggregate_relation_run_fixed
#print axioms aggregate_relation_unresolved
#print axioms aggregate_unified_decide_exact
#print axioms aggregate_unified_preserves_relation
#print axioms aggregate_unified_preserves_activated
#print axioms aggregate_unified_preserves_aggregate
#print axioms aggregate_unified_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

