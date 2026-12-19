import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAnchoredFeedbackNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

def relationFeedbackStep : ParityFeedbackState→ParityFeedbackState
  | .inl b=>.inl b
  | .inr e=>
    match parityFeedbackStep (Sum.inr e) with
    | .inl b=>.inl b
    | .inr r=>if r==e then anchorFeedbackBatch e else Sum.inr r

def relationFeedbackRun (e : Energy) : ParityFeedbackState :=
  relationFeedbackStep^[fuel e+1] (Sum.inr e)

def relationFeedbackSolve (e : Energy) : Option Bool :=
  parityFeedbackAnswer (relationFeedbackRun e)

theorem relation_feedback_step_exact (s : ParityFeedbackState) :
    parityStateFeasible (relationFeedbackStep s)↔parityStateFeasible s := by
  cases s with
  | inl b => rfl
  | inr e =>
    have exactness := parity_feedback_step_exact (Sum.inr e)
    cases p : parityFeedbackStep (Sum.inr e) with
    | inl b => simpa [relationFeedbackStep,p] using exactness
    | inr r =>
      by_cases eq : r=e
      · subst r
        simpa [relationFeedbackStep,p,parityStateFeasible] using anchor_feedback_batch_exact e
      · simpa [relationFeedbackStep,p,eq] using exactness

theorem relation_feedback_iterate_exact (s : ParityFeedbackState) (k : Nat) :
    parityStateFeasible (relationFeedbackStep^[k] s)↔parityStateFeasible s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',relation_feedback_step_exact,ih]

theorem relation_feedback_step_progress (s : ParityFeedbackState) :
    relationFeedbackStep s=s∨parityFeedbackRank (relationFeedbackStep s)<parityFeedbackRank s := by
  cases s with
  | inl b => exact Or.inl rfl
  | inr e =>
    have progress := parity_feedback_step_progress (Sum.inr e)
    cases p : parityFeedbackStep (Sum.inr e) with
    | inl b => simp [relationFeedbackStep,p,parityFeedbackRank]
    | inr r =>
      by_cases eq : r=e
      · subst r
        cases h : anchorFeedbackBatch e with
        | inl b => simp [relationFeedbackStep,p,h,parityFeedbackRank]
        | inr q =>
          simpa [relationFeedbackStep,p,h,parityFeedbackRank] using (anchor_feedback_batch_pending h).1
      · simpa [relationFeedbackStep,p,eq] using progress

theorem relation_feedback_fixed (s : ParityFeedbackState) (k : Nat) (bound : parityFeedbackRank s≤k) :
    relationFeedbackStep (relationFeedbackStep^[k] s)=relationFeedbackStep^[k] s := by
  induction k generalizing s with
  | zero =>
    rcases relation_feedback_step_progress s with same | short
    · exact same
    · omega
  | succ k ih =>
    rcases relation_feedback_step_progress s with same | short
    · simpa only [Function.iterate_fixed same] using same
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem relation_feedback_run_fixed (e : Energy) :
    relationFeedbackStep (relationFeedbackRun e)=relationFeedbackRun e :=
  relation_feedback_fixed _ _ le_rfl

theorem relation_feedback_run_exact (e : Energy) :
    parityStateFeasible (relationFeedbackRun e)↔Feasible e :=
  relation_feedback_iterate_exact (Sum.inr e) _

theorem relation_feedback_solve_exact {e : Energy} {b : Bool} (hit : relationFeedbackSolve e=some b) :
    b=true↔Feasible e := by
  cases h : relationFeedbackRun e with
  | inr r => simp [relationFeedbackSolve,parityFeedbackAnswer,h] at hit
  | inl c =>
    have eq : c=b := by simpa [relationFeedbackSolve,parityFeedbackAnswer,h] using hit
    subst c
    simpa [h,parityStateFeasible] using relation_feedback_run_exact e

theorem relation_feedback_step_resources {s : ParityFeedbackState} {r : Energy}
    (hit : relationFeedbackStep s=Sum.inr r) :
    ∃ e, s=Sum.inr e ∧ Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  cases s with
  | inl b => simp [relationFeedbackStep] at hit
  | inr e =>
    cases p : parityFeedbackStep (Sum.inr e) with
    | inl b => simp [relationFeedbackStep,p] at hit
    | inr q =>
      by_cases eq : q=e
      · subst q
        have h : anchorFeedbackBatch e=Sum.inr r := by simpa [relationFeedbackStep,p] using hit
        exact ⟨e,rfl,(anchor_feedback_batch_pending h).2⟩
      · have same : q=r := by simpa [relationFeedbackStep,p,eq] using hit
        subst q
        exact parity_feedback_step_resources p

theorem relation_feedback_iterate_resources (e : Energy) (k : Nat) {r : Energy}
    (hit : relationFeedbackStep^[k] (Sum.inr e)=Sum.inr r) :
    Budget.mass r≤Budget.mass e ∧ r.2.length≤e.2.length ∧ liveNames r.2⊆liveNames e.2 := by
  induction k generalizing r with
  | zero =>
    have eq : e=r := Sum.inr.inj hit
    subst r
    exact ⟨le_rfl,le_rfl,fun _ h=>h⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hit
    obtain ⟨q,hq,mass,count,names⟩ := relation_feedback_step_resources hit
    obtain ⟨a,b,c⟩ := ih hq
    exact ⟨mass.trans a,count.trans b,fun _ h=>c (names h)⟩

theorem relation_feedback_unresolved_fixed {e r : Energy} (hit : relationFeedbackRun e=Sum.inr r) :
    parityFeedbackStep (Sum.inr r)=Sum.inr r ∧ anchorFeedbackBatch r=Sum.inr r := by
  have fixed := relation_feedback_run_fixed e
  rw [hit] at fixed
  cases p : parityFeedbackStep (Sum.inr r) with
  | inl b => simp [relationFeedbackStep,p] at fixed
  | inr q =>
    by_cases eq : q=r
    · subst q
      exact ⟨rfl,by simpa [relationFeedbackStep,p] using fixed⟩
    · simp [relationFeedbackStep,p,eq] at fixed

theorem relation_feedback_unresolved_clauses {e r : Energy} (hit : relationFeedbackRun e=Sum.inr r) :
    (anchorReports r).any (fun p=>p.2==some true)=false ∧
      TwoSAT.solve (anchorFormula r (anchorReports r))=true ∧
      anchorWitnessCheck r (anchorFormula r (anchorReports r))=false ∧
      anchorPins r (anchorFormula r (anchorReports r))=[] := by
  have fixed := (relation_feedback_unresolved_fixed hit).2
  let f := anchorFormula r (anchorReports r)
  by_cases sat : (anchorReports r).any (fun p=>p.2==some true)=true
  · simp [anchorFeedbackBatch,sat] at fixed
  · cases fit : TwoSAT.solve f with
    | false => simp [anchorFeedbackBatch,f,sat,fit] at fixed
    | true =>
      by_cases witness : anchorWitnessCheck r f=true
      · simp [anchorFeedbackBatch,f,sat,fit,witness] at fixed
      · cases empty : (anchorPins r f).isEmpty with
        | true => exact ⟨Bool.eq_false_iff.mpr sat,rfl,Bool.eq_false_iff.mpr witness,List.isEmpty_iff.mp empty⟩
        | false =>
          have same : Budget.contract r (anchorPins r f)=r := by
            simpa [anchorFeedbackBatch,f,sat,fit,witness,empty] using fixed
          have ne : anchorPins r f≠[] := by intro eq; simp [eq] at empty
          have short := anchor_contract_strict r f ne
          rw [same] at short
          omega

private abbrev E := encEnergy
private abbrev B := encBool
private abbrev S := encSum B E
private abbrev OB := encOption B

attribute [local irreducible] ComputableInPolyTime parityFeedbackStep anchorFeedbackBatch

theorem relation_feedback_step_poly : ComputableInPolyTime relationFeedbackStep S S := by
  let action := parity_feedback_step_poly.comp (sumInr B E)
  let e := fst E E
  let r := snd E E
  let pending := (beq r e).ite (anchor_feedback_batch_poly.comp e) ((sumInr B E).comp r)
  let body := sumElimWithInput
    (left:=fun (_ : Energy) b=>Sum.inl b)
    (right:=fun e r=>if r==e then anchorFeedbackBatch e else Sum.inr r)
    action ((sumInl B E).comp (snd E B)) pending
  refine (sumElim (sumInl B E) body).of_enc_eq ?_
  intro p
  cases p with
  | inl b => rfl
  | inr e =>
    cases h : parityFeedbackStep (Sum.inr e) <;> simp [relationFeedbackStep,Function.comp_apply,h]

private theorem relation_feedback_size_poly :
    PolyBounded (fun e : Energy=>(E e).length) (fun e=>Budget.cap (E e).length+2) :=
  Budget.cap_poly.add (.const 2)

theorem relation_feedback_state_encoded_bound (e : Energy) (k : Nat) :
    (S (relationFeedbackStep^[k] (Sum.inr e))).length≤Budget.cap (E e).length+2 := by
  cases h : relationFeedbackStep^[k] (Sum.inr e) with
  | inl b => simp [encBool_apply]
  | inr r =>
    obtain ⟨mass,count,names⟩ := relation_feedback_iterate_resources e k h
    have bound := Budget.storage_bound mass count names
    rw [encOption_some,List.length_cons] at bound
    change (E r).length+1≤Budget.cap (E e).length at bound
    rw [encSum_inr,List.length_cons]
    omega

theorem relation_feedback_run_poly : ComputableInPolyTime relationFeedbackRun E S :=
  iterate Alternating.rounds_poly (sumInr B E) relation_feedback_step_poly
    relation_feedback_size_poly (fun e i _=>relation_feedback_state_encoded_bound e i)

theorem relation_feedback_solve_poly : ComputableInPolyTime relationFeedbackSolve E OB :=
  ((sumElim (optionSome B) (const (encIn:=E) (encOut:=OB) none)).comp relation_feedback_run_poly).of_enc_eq
    (fun e=>by unfold relationFeedbackSolve; simp only [Function.comp_apply]; cases relationFeedbackRun e <;> rfl)

#print axioms relation_feedback_step_exact
#print axioms relation_feedback_solve_exact
#print axioms relation_feedback_run_fixed
#print axioms relation_feedback_unresolved_fixed
#print axioms relation_feedback_unresolved_clauses
#print axioms relation_feedback_state_encoded_bound
#print axioms relation_feedback_solve_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

