import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateRelationEntry

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration OneSidedObjective TwoArmObjective Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime aggregatePeeledDecide relationFeedbackStep
  activatedBooleanDecide feedbackModelDecide activateEnergy

private abbrev B := encBool
private abbrev E := encEnergy
private abbrev S := encSum B E
private abbrev O := encOption B
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev M := encPair (encList (encPair N I)) (encList encCoupling)
private abbrev H := encPair M I

theorem aggregate_relation_step_poly : ComputableInPolyTime aggregateRelationStep S S := by
  let done := sumInl B E
  let next := relation_feedback_step_poly.comp (sumInr B E)
  let resume := optionElimWithInput (body:=fun (_ : Energy) b=>Sum.inl b)
    aggregate_peeled_decide_poly next (done.comp (snd E B))
  exact (sumElim done resume).of_enc_eq (fun p=>by cases p <;> rfl)

private theorem aggregate_relation_size_poly :
    PolyBounded (fun e : Energy=>(E e).length) (fun e=>Budget.cap (E e).length+2) :=
  Budget.cap_poly.add (.const 2)

theorem aggregate_relation_encoded_bound (e : Energy) (k : Nat) :
    (S (aggregateRelationStep^[k] (Sum.inr e))).length≤Budget.cap (E e).length+2 := by
  cases h : aggregateRelationStep^[k] (Sum.inr e) with
  | inl b => simp [encBool_apply]
  | inr r =>
    obtain ⟨mass,count,names⟩ := aggregate_relation_iterate_resources e k h
    have bound := Budget.storage_bound mass count names
    rw [encOption_some,List.length_cons] at bound
    change (E r).length+1≤Budget.cap (E e).length at bound
    rw [encSum_inr,List.length_cons]
    omega

theorem aggregate_relation_run_poly : ComputableInPolyTime aggregateRelationRun E S :=
  iterate Alternating.rounds_poly (sumInr B E) aggregate_relation_step_poly
    aggregate_relation_size_poly (fun e i _=>aggregate_relation_encoded_bound e i)

theorem aggregate_residual_fallback_poly : ComputableInPolyTime aggregateResidualFallback E O := by
  have frame : ComputableInPolyTime (fun e : Energy=>(activateEnergy e,0)) E H :=
    activate_energy_poly.prod (const (encOut:=I) 0)
  have next : ComputableInPolyTime (fun e : Energy=>feedbackModelDecide (activateEnergy e,0)) E O :=
    feedback_model_decide_poly.comp' frame
  exact Recover.FourBoundary.or_else_poly activated_boolean_decide_poly next

attribute [local irreducible] aggregateResidualFallback aggregateRelationRun

theorem aggregate_unified_decide_poly : ComputableInPolyTime aggregateUnifiedDecide E O := by
  let residual := aggregate_residual_fallback_poly.comp (snd E E)
  let original := activated_boolean_decide_poly.comp (fst E E)
  let later := Recover.FourBoundary.or_else_poly residual original
  refine (sumElimWithInput (left:=fun (_ : Energy) b=>some b)
    (right:=fun e r=>(aggregateResidualFallback r).orElse fun _=>activatedBooleanDecide e)
    aggregate_relation_run_poly ((optionSome B).comp (snd E B)) later).of_enc_eq ?_
  intro e
  cases h : aggregateRelationRun e <;> simp [aggregateUnifiedDecide,h]

def aggregateResidualEnergy (e : Energy) : Energy :=
  match aggregateRelationRun e with
  | .inl _=>e
  | .inr r=>r

def aggregateTerminal (r : Energy) : Prop :=
  aggregatePeeledDecide r=none ∧
    parityFeedbackStep (Sum.inr r)=Sum.inr r ∧ anchorFeedbackBatch r=Sum.inr r ∧
    aggregateResidualFallback r=none

def aggregateFinish (fallback : Energy→Bool) (e : Energy) : Bool :=
  (aggregateUnifiedDecide e).getD (fallback (aggregateResidualEnergy e))

theorem aggregate_finish_exact (fallback : Energy→Bool)
    (correct : ∀ r,aggregateTerminal r→(fallback r=true↔Feasible r)) (e : Energy) :
    aggregateFinish fallback e=true↔Feasible e := by
  cases hit : aggregateUnifiedDecide e with
  | some b => simpa [aggregateFinish,hit] using aggregate_unified_decide_exact hit
  | none =>
    obtain ⟨r,run,exactness,agg,parity,anchor,off,_⟩ := aggregate_unified_unresolved hit
    simpa [aggregateFinish,hit,aggregateResidualEnergy,run] using
      (correct r ⟨agg,parity,anchor,off⟩).trans exactness

theorem aggregate_residual_energy_poly : ComputableInPolyTime aggregateResidualEnergy E E := by
  refine (sumElimWithInput (left:=fun (e : Energy) (_ : Bool)=>e)
    (right:=fun (_ : Energy) (r : Energy)=>r) aggregate_relation_run_poly (fst E B) (snd E E)).of_enc_eq ?_
  intro e
  cases h : aggregateRelationRun e <;> simp [aggregateResidualEnergy,h]

theorem aggregate_finish_poly {fallback : Energy→Bool} (time : ComputableInPolyTime fallback E B) :
    ComputableInPolyTime (aggregateFinish fallback) E B :=
  optionGetDWithInput aggregate_unified_decide_poly (time.comp aggregate_residual_energy_poly)

theorem P_eq_NP_of_aggregate_terminal_solver (fallback : Energy→Bool)
    (time : ComputableInPolyTime fallback E B)
    (correct : ∀ r,aggregateTerminal r→(fallback r=true↔Feasible r))
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  exact Fixed.P_eq_NP_of_fixed_solver (aggregateFinish fallback) (aggregate_finish_poly time)
    (fun e _=>aggregate_finish_exact fallback correct e) enc

theorem P_eq_NP_of_aggregate_unified_complete
    (total : ∀ e,Fixed.run e=none→∃ b,aggregateUnifiedDecide e=some b)
    {α : Type} (enc : α ↪ List Bool) : P enc=NP enc := by
  let check := fun e=>(aggregateUnifiedDecide e).getD false
  have native : ComputableInPolyTime check E B :=
    optionGetDWithInput aggregate_unified_decide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e pending
  obtain ⟨b,hit⟩ := total e pending
  simpa [check,hit] using aggregate_unified_decide_exact hit

#print axioms aggregate_relation_step_poly
#print axioms aggregate_relation_encoded_bound
#print axioms aggregate_relation_run_poly
#print axioms aggregate_unified_decide_poly
#print axioms aggregate_finish_exact
#print axioms aggregate_finish_poly
#print axioms P_eq_NP_of_aggregate_terminal_solver
#print axioms P_eq_NP_of_aggregate_unified_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

