import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMixedCompileNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBoundedNative
import ResidualNAEQuadraticCliqueResidualNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

def rawResidualQuery (e : Energy) : Residual.Query := (e.2.length+1,e)

def rawResidualDecide (e : Energy) : Option Bool := Residual.run (rawResidualQuery e)

theorem raw_residual_decide_exact {e : Energy} {b : Bool} (hit : rawResidualDecide e=some b) :
    b=true↔Feasible e := Residual.run_exact hit

def rawBooleanDecide (e : Energy) : Option Bool :=
  match Alternating.close e with
  | none=>some false
  | some r=>(Iteration.terminal r).orElse fun _=>(rawResidualDecide r).orElse fun _=>rawResidualDecide e

theorem raw_boolean_decide_exact {e : Energy} {b : Bool} (hit : rawBooleanDecide e=some b) :
    b=true↔Feasible e := by
  cases close : Alternating.close e with
  | none =>
    have eq : b=false := (Option.some.inj (show some false=some b from by simpa [rawBooleanDecide,close] using hit)).symm
    have no : ¬Feasible e := by
      have exact := Alternating.close_exact e
      rw [close] at exact
      exact (fun f=>exact.mpr f)
    simp [eq,no]
  | some r =>
    have same : Feasible r↔Feasible e := by
      have eq := Alternating.close_exact e
      rw [close] at eq
      exact eq
    cases first : Iteration.terminal r with
    | some a =>
      exact (Iteration.terminal_exact (show Iteration.terminal r=some b from by simpa [rawBooleanDecide,close,first] using hit)).trans same
    | none =>
      cases next : rawResidualDecide r with
      | some a =>
        exact (raw_residual_decide_exact (show rawResidualDecide r=some b from by simpa [rawBooleanDecide,close,first,next] using hit)).trans same
      | none => exact raw_residual_decide_exact (show rawResidualDecide e=some b from by simpa [rawBooleanDecide,close,first,next] using hit)

theorem raw_boolean_preserves_fixed {e : Energy} {b : Bool} (hit : Fixed.run e=some b) :
    rawBooleanDecide e=some b := by
  cases close : Alternating.close e with
  | none => simpa [rawBooleanDecide,close,Fixed.run,Alternating.finish] using hit
  | some r =>
    have terminal : Iteration.terminal r=some b := by simpa [Fixed.run,close,Alternating.finish] using hit
    simp [rawBooleanDecide,close,terminal]

theorem raw_boolean_preserves_residual {e : Energy} {b : Bool} (hit : rawResidualDecide e=some b) :
    rawBooleanDecide e=some b := by
  have available : ∃ a,rawBooleanDecide e=some a := by
    cases close : Alternating.close e with
    | none => exact ⟨false,by simp [rawBooleanDecide,close]⟩
    | some r =>
      cases first : Iteration.terminal r with
      | some a => exact ⟨a,by simp [rawBooleanDecide,close,first]⟩
      | none =>
        cases next : rawResidualDecide r with
        | some a => exact ⟨a,by simp [rawBooleanDecide,close,first,next]⟩
        | none => exact ⟨b,by simp [rawBooleanDecide,close,first,next,hit]⟩
  obtain ⟨a,ha⟩ := available
  have eq : a=b := Bool.eq_iff_iff.mpr ((raw_boolean_decide_exact ha).trans (raw_residual_decide_exact hit).symm)
  exact eq ▸ ha

def rawModelEnergy (p : ThresholdModel) : Energy :=
  let q := signPairNormalize p
  if scopeComplete q.1 then signDomainEnergy q
  else mixedEnergy (scopeClosure q.1) q

theorem raw_model_energy_exact (p : ThresholdModel) :
    Feasible (rawModelEnergy p)↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  let q := signPairNormalize p
  have norm := sign_pair_normalize_exact p
  by_cases complete : scopeComplete q.1=true
  · have eq := scope_complete_sign_domain_exact q complete
    simpa [rawModelEnergy,q,complete] using eq.symm.trans norm.symm
  · have eq := mixed_closure_energy_exact q
    simpa [rawModelEnergy,q,complete] using eq.trans norm.symm

def rawModelDecide (p : ThresholdModel) : Option Bool := rawBooleanDecide (rawModelEnergy p)

theorem raw_model_decide_exact {p : ThresholdModel} {b : Bool} (hit : rawModelDecide p=some b) :
    b=true↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 :=
  (raw_boolean_decide_exact hit).trans (raw_model_energy_exact p)

def activatedBooleanDecide (e : Energy) : Option Bool :=
  (rawBooleanDecide e).orElse fun _=>rawModelDecide (activateEnergy e,0)

theorem activated_boolean_decide_exact {e : Energy} {b : Bool} (hit : activatedBooleanDecide e=some b) :
    b=true↔Feasible e := by
  cases h : rawBooleanDecide e with
  | some a => exact raw_boolean_decide_exact (show rawBooleanDecide e=some b from by simpa [activatedBooleanDecide,h] using hit)
  | none =>
    have out : rawModelDecide (activateEnergy e,0)=some b := by simpa [activatedBooleanDecide,h] using hit
    exact (raw_model_decide_exact out).trans (activated_negative_iff e)

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ds := encList (encPair N I)
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I
private abbrev E := encEnergy
private abbrev O := encOption B

theorem raw_residual_query_poly : ComputableInPolyTime rawResidualQuery E Residual.encQuery :=
  (unary_add' ((length_list encCoupling).comp (snd I Ws)) (const 1)).prod id'

theorem raw_residual_decide_poly : ComputableInPolyTime rawResidualDecide E O :=
  Residual.run_poly.comp raw_residual_query_poly

theorem raw_boolean_decide_poly : ComputableInPolyTime rawBooleanDecide E O := by
  let terminal := Iteration.terminal_poly.comp (snd E E)
  let reduced := raw_residual_decide_poly.comp (snd E E)
  let original := raw_residual_decide_poly.comp (fst E E)
  let body := Recover.FourBoundary.or_else_poly terminal (Recover.FourBoundary.or_else_poly reduced original)
  exact (optionElimWithInput (body:=fun (e : Energy) r=>(Iteration.terminal r).orElse fun _=>
    (rawResidualDecide r).orElse fun _=>rawResidualDecide e) Alternating.close_poly (const (some false)) body).of_enc_eq
    (fun e=>by unfold rawBooleanDecide; cases Alternating.close e <;> rfl)

theorem raw_model_energy_poly : ComputableInPolyTime rawModelEnergy H E := by
  let q := sign_pair_normalize_poly
  let complete := scope_complete_poly.comp q.fst'
  let direct := sign_domain_energy_poly.comp q
  let mixed := mixed_closure_energy_poly.comp q
  exact complete.ite direct mixed

theorem raw_model_decide_poly : ComputableInPolyTime rawModelDecide H O :=
  raw_boolean_decide_poly.comp raw_model_energy_poly

attribute [local irreducible] rawModelDecide rawBooleanDecide activateEnergy

theorem activated_boolean_decide_poly : ComputableInPolyTime activatedBooleanDecide E O := by
  have frame : ComputableInPolyTime (fun e : Energy=>(activateEnergy e,0)) E H :=
    activate_energy_poly.prod (const (encOut:=I) 0)
  have next : ComputableInPolyTime (fun e : Energy=>rawModelDecide (activateEnergy e,0)) E O :=
    raw_model_decide_poly.comp' frame
  exact Recover.FourBoundary.or_else_poly raw_boolean_decide_poly next

theorem P_eq_NP_of_activated_boolean_complete
    (total : ∀ e,∃ b,activatedBooleanDecide e=some b) {α : Type} (enc : α ↪ List Bool) :
    P enc=NP enc := by
  let check := fun e=> (activatedBooleanDecide e).getD false
  have native : ComputableInPolyTime check E B := optionGetDWithInput activated_boolean_decide_poly (const false)
  apply Fixed.P_eq_NP_of_fixed_solver check native
  intro e _
  obtain ⟨b,h⟩ := total e
  simpa [check,h] using activated_boolean_decide_exact h

#print axioms raw_boolean_decide_exact
#print axioms raw_boolean_preserves_fixed
#print axioms raw_boolean_preserves_residual
#print axioms raw_model_energy_exact
#print axioms raw_model_decide_exact
#print axioms activated_boolean_decide_exact
#print axioms raw_model_decide_poly
#print axioms activated_boolean_decide_poly
#print axioms P_eq_NP_of_activated_boolean_complete

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
