import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmParityFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration
set_option maxHeartbeats 3500000

def parityFeedbackStep : ParityFeedbackState→ParityFeedbackState
  | .inl b=>.inl b
  | .inr e=>(rawBooleanDecide e).elim (parityFeedbackBatch e) Sum.inl

def parityFeedbackRank : ParityFeedbackState→Nat
  | .inl _=>0
  | .inr e=>fuel e+1

def parityFeedbackRun (e : Energy) : ParityFeedbackState :=
  parityFeedbackStep^[fuel e+1] (Sum.inr e)

def parityFeedbackAnswer : ParityFeedbackState→Option Bool
  | .inl b=>some b
  | .inr _=>none

def parityFeedbackSolve (e : Energy) : Option Bool := parityFeedbackAnswer (parityFeedbackRun e)

theorem parity_feedback_step_exact (s : ParityFeedbackState) :
    parityStateFeasible (parityFeedbackStep s)↔parityStateFeasible s := by
  cases s with
  | inl b => rfl
  | inr e =>
    cases h : rawBooleanDecide e with
    | some b => simpa [parityFeedbackStep,h,parityStateFeasible] using raw_boolean_decide_exact h
    | none => simpa [parityFeedbackStep,h,parityStateFeasible] using parity_feedback_batch_exact e

theorem parity_feedback_iterate_exact (s : ParityFeedbackState) (k : Nat) :
    parityStateFeasible (parityFeedbackStep^[k] s)↔parityStateFeasible s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',parity_feedback_step_exact,ih]

theorem parity_feedback_step_progress (s : ParityFeedbackState) :
    parityFeedbackStep s=s∨parityFeedbackRank (parityFeedbackStep s)<parityFeedbackRank s := by
  cases s with
  | inl b => exact Or.inl rfl
  | inr e =>
    cases h : rawBooleanDecide e with
    | some b => simp [parityFeedbackStep,h,parityFeedbackRank]
    | none =>
      cases batch : parityFeedbackBatch e with
      | inl b => simp [parityFeedbackStep,h,batch,parityFeedbackRank]
      | inr r =>
        have g := (parity_feedback_batch_pending batch).1
        simpa [parityFeedbackStep,h,batch,parityFeedbackRank] using g

theorem parity_feedback_fixed (s : ParityFeedbackState) (k : Nat) (bound : parityFeedbackRank s≤k) :
    parityFeedbackStep (parityFeedbackStep^[k] s)=parityFeedbackStep^[k] s := by
  induction k generalizing s with
  | zero =>
    rcases parity_feedback_step_progress s with same | short
    · exact same
    · omega
  | succ k ih =>
    rcases parity_feedback_step_progress s with same | short
    · simpa only [Function.iterate_fixed same] using same
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem parity_feedback_run_fixed (e : Energy) :
    parityFeedbackStep (parityFeedbackRun e)=parityFeedbackRun e :=
  parity_feedback_fixed _ _ le_rfl

theorem parity_feedback_run_exact (e : Energy) :
    parityStateFeasible (parityFeedbackRun e)↔Feasible e :=
  parity_feedback_iterate_exact (Sum.inr e) _

theorem parity_feedback_solve_exact {e : Energy} {b : Bool} (hit : parityFeedbackSolve e=some b) :
    b=true↔Feasible e := by
  cases h : parityFeedbackRun e with
  | inr r => simp [parityFeedbackSolve,parityFeedbackAnswer,h] at hit
  | inl c =>
    have eq : c=b := by simpa [parityFeedbackSolve,parityFeedbackAnswer,h] using hit
    subst c
    simpa [h,parityStateFeasible] using parity_feedback_run_exact e

theorem parity_feedback_step_resources {s : ParityFeedbackState} {r : Energy}
    (hit : parityFeedbackStep s=Sum.inr r) :
    ∃ e, s=Sum.inr e ∧ Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  cases s with
  | inl b => simp [parityFeedbackStep] at hit
  | inr e =>
    cases h : rawBooleanDecide e with
    | some b => simp [parityFeedbackStep,h] at hit
    | none =>
      have batch : parityFeedbackBatch e=Sum.inr r := by simpa [parityFeedbackStep,h] using hit
      exact ⟨e,rfl,(parity_feedback_batch_pending batch).2⟩

theorem parity_feedback_iterate_resources (e : Energy) (k : Nat) {r : Energy}
    (hit : parityFeedbackStep^[k] (Sum.inr e)=Sum.inr r) :
    Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  induction k generalizing r with
  | zero =>
    have eq : e=r := Sum.inr.inj hit
    subst r
    exact ⟨le_rfl,le_rfl,fun _ h=>h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hit
    obtain ⟨q,hq,mass,count,names⟩ := parity_feedback_step_resources hit
    obtain ⟨a,b,c⟩ := ih hq
    exact ⟨mass.trans a,count.trans b,fun _ h=>c (names h)⟩

theorem parity_feedback_unresolved {e r : Energy} (hit : parityFeedbackRun e=Sum.inr r) :
    rawBooleanDecide r=none ∧
      (parityReports r).any parityReportSat=false ∧
      (parityReports r).any parityReportReject=false ∧ parityFeedbackPins r=[] := by
  have fixed := parity_feedback_run_fixed e
  rw [hit] at fixed
  cases h : rawBooleanDecide r with
  | some b => simp [parityFeedbackStep,h] at fixed
  | none =>
    have eq : parityFeedbackBatch r=Sum.inr r := by simpa [parityFeedbackStep,h] using fixed
    by_cases yes : (parityReports r).any parityReportSat=true
    · simp [parityFeedbackBatch,yes] at eq
    · by_cases no : (parityReports r).any parityReportReject=true
      · simp [parityFeedbackBatch,yes,no] at eq
      · cases empty : (parityFeedbackPins r).isEmpty with
        | true =>
          exact ⟨rfl,Bool.eq_false_iff.mpr yes,Bool.eq_false_iff.mpr no,(List.isEmpty_iff.mp empty)⟩
        | false =>
          cases sat : Cslib.Complexity.XORSAT.solve (CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.equations (parityFeedbackPins r)) with
          | false => simp [parityFeedbackBatch,yes,no,empty,sat] at eq
          | true =>
            have same : Budget.contract r (parityFeedbackPins r)=r := by
              simpa [parityFeedbackBatch,yes,no,empty,sat] using eq
            have ne : parityFeedbackPins r≠[] := by intro h; simp [h] at empty
            have short := parity_feedback_contract_strict r ne
            rw [same] at short
            omega

theorem parity_feedback_unresolved_projections {e r : Energy} (hit : parityFeedbackRun e=Sum.inr r) :
    ∀ p∈Recover.PairBoundary.candidates r.2,∀ b,rawBooleanDecide (parityProjection r p b)=none := by
  obtain ⟨_,sat,_,pins⟩ := parity_feedback_unresolved hit
  intro p pm b
  have report : parityReport r p∈parityReports r := List.mem_map_of_mem pm
  have noSat : parityReportSat (parityReport r p)=false := by
    by_cases good : parityReportSat (parityReport r p)=true
    · have any : (parityReports r).any parityReportSat=true := List.any_eq_true.mpr ⟨_,report,good⟩
      rw [sat] at any
      contradiction
    · exact Bool.eq_false_iff.mpr good
  have noPin : parityReportPins (parityReport r p)=[] := by
    by_contra nonempty
    obtain ⟨v,vm⟩ := List.exists_mem_of_ne_nil _ nonempty
    have inAll : v∈parityFeedbackPins r := List.mem_flatMap.mpr ⟨_,report,vm⟩
    rw [pins] at inAll
    contradiction
  cases h0 : rawBooleanDecide (parityProjection r p false) with
  | none =>
    cases h1 : rawBooleanDecide (parityProjection r p true) with
    | none => cases b <;> assumption
    | some v => cases v <;> simp [parityReportPins,parityReportSat,parityReport,h0,h1] at noPin noSat
  | some v => cases v <;> simp [parityReportPins,parityReportSat,parityReport,h0] at noPin noSat

#print axioms parity_feedback_step_exact
#print axioms parity_feedback_run_exact
#print axioms parity_feedback_run_fixed
#print axioms parity_feedback_iterate_resources
#print axioms parity_feedback_unresolved_projections
#print axioms parity_feedback_solve_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
