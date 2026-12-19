import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregatePeelWithNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmAggregateRelationEntryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Iteration OneSidedObjective TwoArmObjective Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

abbrev AggregateOracle := Energy→Option Bool

def AggregateOracleSound (oracle : AggregateOracle) : Prop :=
  ∀ {e : Energy} {b : Bool}, oracle e=some b → (b=true↔Feasible e)

def aggregateOracleStep (oracle : AggregateOracle) : ParityFeedbackState→ParityFeedbackState
  | .inl b=>.inl b
  | .inr e=>(oracle e).elim (aggregateRelationStep (Sum.inr e)) Sum.inl

def aggregateOracleRun (oracle : AggregateOracle) (e : Energy) : ParityFeedbackState :=
  (aggregateOracleStep oracle)^[fuel e+1] (Sum.inr e)

theorem aggregate_oracle_step_exact {oracle : AggregateOracle} (sound : AggregateOracleSound oracle)
    (s : ParityFeedbackState) : parityStateFeasible (aggregateOracleStep oracle s)↔parityStateFeasible s := by
  cases s with
  | inl b => rfl
  | inr e =>
    cases h : oracle e with
    | none => simpa [aggregateOracleStep,h] using aggregate_relation_step_exact (Sum.inr e)
    | some b => simpa [aggregateOracleStep,h,parityStateFeasible] using sound h

theorem aggregate_oracle_step_progress (oracle : AggregateOracle) (s : ParityFeedbackState) :
    aggregateOracleStep oracle s=s∨parityFeedbackRank (aggregateOracleStep oracle s)<parityFeedbackRank s := by
  cases s with
  | inl b => exact Or.inl rfl
  | inr e =>
    cases h : oracle e with
    | none => simpa [aggregateOracleStep,h] using aggregate_relation_step_progress (Sum.inr e)
    | some b => simp [aggregateOracleStep,h,parityFeedbackRank]

theorem aggregate_oracle_iterate_exact {oracle : AggregateOracle} (sound : AggregateOracleSound oracle)
    (s : ParityFeedbackState) (k : Nat) :
    parityStateFeasible ((aggregateOracleStep oracle)^[k] s)↔parityStateFeasible s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',aggregate_oracle_step_exact sound,ih]

theorem aggregate_oracle_fixed (oracle : AggregateOracle) (s : ParityFeedbackState) (k : Nat)
    (bound : parityFeedbackRank s≤k) :
    aggregateOracleStep oracle ((aggregateOracleStep oracle)^[k] s)=(aggregateOracleStep oracle)^[k] s := by
  induction k generalizing s with
  | zero =>
    rcases aggregate_oracle_step_progress oracle s with same|short
    · exact same
    · omega
  | succ k ih =>
    rcases aggregate_oracle_step_progress oracle s with same|short
    · simpa only [Function.iterate_fixed same] using same
    · rw [Function.iterate_succ_apply]
      exact ih _ (by omega)

theorem aggregate_oracle_run_exact {oracle : AggregateOracle} (sound : AggregateOracleSound oracle) (e : Energy) :
    parityStateFeasible (aggregateOracleRun oracle e)↔Feasible e :=
  aggregate_oracle_iterate_exact sound (Sum.inr e) _

theorem aggregate_oracle_run_fixed (oracle : AggregateOracle) (e : Energy) :
    aggregateOracleStep oracle (aggregateOracleRun oracle e)=aggregateOracleRun oracle e :=
  aggregate_oracle_fixed oracle _ _ le_rfl

theorem aggregate_oracle_step_pending {oracle : AggregateOracle} {s : ParityFeedbackState} {r : Energy}
    (hit : aggregateOracleStep oracle s=Sum.inr r) :
    ∃ e, s=Sum.inr e ∧ oracle e=none ∧ aggregateRelationStep s=Sum.inr r := by
  cases s with
  | inl b => simp [aggregateOracleStep] at hit
  | inr e =>
    cases h : oracle e with
    | some b => simp [aggregateOracleStep,h] at hit
    | none => exact ⟨e,rfl,h,by simpa [aggregateOracleStep,h] using hit⟩

theorem aggregate_oracle_iterate_pending (oracle : AggregateOracle) (e : Energy) (k : Nat) {r : Energy}
    (hit : (aggregateOracleStep oracle)^[k] (Sum.inr e)=Sum.inr r) :
    aggregateRelationStep^[k] (Sum.inr e)=Sum.inr r := by
  induction k generalizing r with
  | zero => exact hit
  | succ k ih =>
    rw [Function.iterate_succ_apply'] at hit ⊢
    obtain ⟨q,prev,_,next⟩ := aggregate_oracle_step_pending hit
    rw [ih prev]
    simpa [prev] using next

theorem aggregate_oracle_unresolved {oracle : AggregateOracle} {e r : Energy}
    (hit : aggregateOracleRun oracle e=Sum.inr r) :
    oracle r=none ∧ aggregateRelationRun e=Sum.inr r := by
  have fixed := aggregate_oracle_run_fixed oracle e
  rw [hit] at fixed
  obtain ⟨q,same,off,_⟩ := aggregate_oracle_step_pending fixed
  have eq : r=q := Sum.inr.inj same
  subst q
  exact ⟨off,aggregate_oracle_iterate_pending oracle e _ hit⟩

def aggregateOracleDecide (oracle : AggregateOracle) (e : Energy) : Option Bool :=
  match aggregateOracleRun oracle e with
  | .inl b=>some b
  | .inr r=>(aggregateResidualFallback r).orElse fun _=>activatedBooleanDecide e

theorem aggregate_oracle_decide_exact {oracle : AggregateOracle} (sound : AggregateOracleSound oracle)
    {e : Energy} {b : Bool} (hit : aggregateOracleDecide oracle e=some b) : b=true↔Feasible e := by
  have read := aggregate_oracle_run_exact sound e
  cases h : aggregateOracleRun oracle e with
  | inl c =>
    have eq : c=b := by simpa [aggregateOracleDecide,h] using hit
    simpa [h,eq,parityStateFeasible] using read
  | inr r =>
    have previous := (aggregate_oracle_unresolved h).2
    have yes : aggregateUnifiedDecide e=some b := by
      simpa [aggregateOracleDecide,h,aggregateUnifiedDecide,previous] using hit
    exact aggregate_unified_decide_exact yes

theorem aggregate_oracle_preserves_old {oracle : AggregateOracle} (sound : AggregateOracleSound oracle)
    {e : Energy} {b : Bool} (hit : aggregateUnifiedDecide e=some b) : aggregateOracleDecide oracle e=some b := by
  cases h : aggregateOracleRun oracle e with
  | inl c =>
    have yes : aggregateOracleDecide oracle e=some c := by simp [aggregateOracleDecide,h]
    have same : c=b := Bool.eq_iff_iff.mpr ((aggregate_oracle_decide_exact sound yes).trans
      (aggregate_unified_decide_exact hit).symm)
    simpa [same] using yes
  | inr r =>
    have previous := (aggregate_oracle_unresolved h).2
    simpa [aggregateOracleDecide,h,aggregateUnifiedDecide,previous] using hit

theorem aggregate_oracle_preserves_new {oracle : AggregateOracle} {e : Energy} {b : Bool}
    (hit : oracle e=some b) : aggregateOracleDecide oracle e=some b := by
  have first : aggregateOracleStep oracle (Sum.inr e)=Sum.inl b := by simp [aggregateOracleStep,hit]
  have stays : aggregateOracleStep oracle (Sum.inl b)=Sum.inl b := rfl
  have run : aggregateOracleRun oracle e=Sum.inl b := by
    rw [aggregateOracleRun,Function.iterate_succ_apply,first,Function.iterate_fixed stays]
  simp [aggregateOracleDecide,run]

theorem aggregate_oracle_decide_unresolved {oracle : AggregateOracle}
    {e : Energy} (hit : aggregateOracleDecide oracle e=none) :
    ∃ r,aggregateOracleRun oracle e=Sum.inr r ∧ (Feasible r↔Feasible e) ∧
      oracle r=none ∧ aggregateTerminal r := by
  cases h : aggregateOracleRun oracle e with
  | inl b => simp [aggregateOracleDecide,h] at hit
  | inr r =>
    obtain ⟨off,previous⟩ := aggregate_oracle_unresolved h
    have oldNone : aggregateUnifiedDecide e=none := by
      simpa [aggregateOracleDecide,h,aggregateUnifiedDecide,previous] using hit
    obtain ⟨q,run,exactness,agg,p,a,rest,_⟩ := aggregate_unified_unresolved oldNone
    have eq : q=r := Sum.inr.inj (run.symm.trans previous)
    subst q
    exact ⟨r,rfl,exactness,off,agg,p,a,rest⟩

private abbrev B := encBool
private abbrev E := encEnergy
private abbrev S := encSum B E
private abbrev O := encOption B

attribute [local irreducible] aggregateRelationStep aggregateResidualFallback activatedBooleanDecide

theorem aggregate_oracle_step_poly {oracle : AggregateOracle} (time : ComputableInPolyTime oracle E O) :
    ComputableInPolyTime (aggregateOracleStep oracle) S S := by
  let done := sumInl B E
  let next := aggregate_relation_step_poly.comp (sumInr B E)
  let resume := optionElimWithInput (body:=fun (_ : Energy) b=>Sum.inl b)
    time next (done.comp (snd E B))
  exact (sumElim done resume).of_enc_eq (fun p=>by cases p <;> rfl)

private theorem aggregate_oracle_size_poly :
    PolyBounded (fun e : Energy=>(E e).length) (fun e=>Budget.cap (E e).length+2) :=
  Budget.cap_poly.add (.const 2)

theorem aggregate_oracle_encoded_bound (oracle : AggregateOracle) (e : Energy) (k : Nat) :
    (S ((aggregateOracleStep oracle)^[k] (Sum.inr e))).length≤Budget.cap (E e).length+2 := by
  cases h : (aggregateOracleStep oracle)^[k] (Sum.inr e) with
  | inl b => simp [encBool_apply]
  | inr r =>
    have prev := aggregate_oracle_iterate_pending oracle e k h
    simpa [prev,h] using aggregate_relation_encoded_bound e k

theorem aggregate_oracle_run_poly {oracle : AggregateOracle} (time : ComputableInPolyTime oracle E O) :
    ComputableInPolyTime (aggregateOracleRun oracle) E S :=
  iterate Alternating.rounds_poly (sumInr B E) (aggregate_oracle_step_poly time)
    aggregate_oracle_size_poly (fun e i _=>aggregate_oracle_encoded_bound oracle e i)

attribute [local irreducible] aggregateOracleRun

theorem aggregate_oracle_decide_poly {oracle : AggregateOracle} (time : ComputableInPolyTime oracle E O) :
    ComputableInPolyTime (aggregateOracleDecide oracle) E O := by
  let residual := aggregate_residual_fallback_poly.comp (snd E E)
  let original := activated_boolean_decide_poly.comp (fst E E)
  let later := Recover.FourBoundary.or_else_poly residual original
  refine (sumElimWithInput (left:=fun (_ : Energy) b=>some b)
    (right:=fun e r=>(aggregateResidualFallback r).orElse fun _=>activatedBooleanDecide e)
    (aggregate_oracle_run_poly time) ((optionSome B).comp (snd E B)) later).of_enc_eq ?_
  intro e
  cases h : aggregateOracleRun oracle e <;> simp [aggregateOracleDecide,h]

def sharpUnifiedDecide : Energy→Option Bool := aggregateOracleDecide sharpAggregateDecide

theorem sharp_unified_decide_exact {e : Energy} {b : Bool} (hit : sharpUnifiedDecide e=some b) :
    b=true↔Feasible e := aggregate_oracle_decide_exact (fun h=>sharp_aggregate_decide_exact h) hit

theorem sharp_unified_decide_poly : ComputableInPolyTime sharpUnifiedDecide E O :=
  aggregate_oracle_decide_poly sharp_aggregate_decide_poly

theorem sharp_unified_preserves_old {e : Energy} {b : Bool} (hit : aggregateUnifiedDecide e=some b) :
    sharpUnifiedDecide e=some b := aggregate_oracle_preserves_old (fun h=>sharp_aggregate_decide_exact h) hit

theorem sharp_unified_unresolved {e : Energy} (hit : sharpUnifiedDecide e=none) :
    ∃ r,aggregateOracleRun sharpAggregateDecide e=Sum.inr r ∧ (Feasible r↔Feasible e) ∧
      sharpAggregateDecide r=none ∧ aggregateTerminal r :=
  aggregate_oracle_decide_unresolved hit

#print axioms aggregate_oracle_iterate_pending
#print axioms aggregate_oracle_decide_unresolved
#print axioms aggregate_oracle_decide_poly
#print axioms sharp_unified_decide_exact
#print axioms sharp_unified_decide_poly
#print axioms sharp_unified_preserves_old
#print axioms sharp_unified_unresolved

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

