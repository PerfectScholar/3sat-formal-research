import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmScopeFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime rawBooleanDecide scopeCandidate

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev Ds := encList (encPair N I)
private abbrev Ws := encList encCoupling
private abbrev M := encPair Ds Ws
private abbrev H := encPair M I
private abbrev P := encPair H Ns
private abbrev Q := encPair P N

theorem scope_feedback_candidate_poly :
    ComputableInPolyTime (fun p : (ThresholdModel×List Nat)×Nat=>scopeFeedbackCandidate p.1.1 p.1.2 p.2) Q B := by
  let env := fst P N
  let p := env.fst'
  let ns := env.snd'
  let u := snd P N
  let away := bool_not.comp (contains ns u)
  let safe := scope_candidate_poly.comp ((p.fst'.prod ns).prod u)
  let projection := zero_projection_poly.comp (p.prod u)
  let code := mixed_energy_poly.comp (ns.prod projection)
  let check := beq (raw_boolean_decide_poly.comp code) (const (encOut:=encOption B) (some false))
  exact bool_and' away (bool_or' safe check)

theorem scope_feedback_find_poly :
    ComputableInPolyTime (fun p : ThresholdModel×List Nat=>scopeFeedbackFind p.1 p.2) P (encOption N) :=
  findWithInput (test:=fun (p : ThresholdModel×List Nat) u=>scopeFeedbackCandidate p.1 p.2 u)
    (model_names_poly.comp (fst H Ns).fst') scope_feedback_candidate_poly

theorem scope_feedback_advance_poly :
    ComputableInPolyTime (fun p : ThresholdModel×List Nat=>scopeFeedbackAdvance p.1 p.2) P Ns :=
  optionElimWithInput (body:=fun (p : ThresholdModel×List Nat) u=>u::p.2)
    scope_feedback_find_poly (snd H Ns) (cons' (snd P N) (fst P N).snd')

private def feedbackListBound (p : ThresholdModel) : Nat :=
  let n := (Ns (modelNames p.1)).length
  n*(2*n+1)

private theorem feedback_list_bound_poly :
    PolyBounded (fun p : ThresholdModel=>(H p).length) feedbackListBound := by
  unfold feedbackListBound
  have h := (model_names_poly.comp (fst M I)).polyBounded_length
  exact h.mul (((PolyBounded.const 2).mul h).add (.const 1))

theorem scope_feedback_iterate_encoded (p : ThresholdModel) (i : Nat) :
    (Ns ((scopeFeedbackAdvance p)^[i] (thresholdScope p))).length ≤ feedbackListBound p := by
  let ns := (scopeFeedbackAdvance p)^[i] (thresholdScope p)
  let n := (Ns (modelNames p.1)).length
  obtain ⟨nd,sub,_⟩ := scope_feedback_iterate p (thresholdScope p) i
    (threshold_scope_support p).1 (threshold_scope_support p).2
  have len : ns.length≤n := (nd.length_le_of_subset sub).trans (length_le_length_encList N _)
  have bits : ∀ v∈ns,(N v).length≤n := fun v vm=>length_le_encList_of_mem N (sub vm)
  exact (length_encList_le N ns bits).trans (Nat.mul_le_mul_right _ len)

theorem scope_feedback_poly : ComputableInPolyTime scopeFeedback H Ns :=
  iterateWith (step:=scopeFeedbackAdvance) id' ((length_list N).comp (model_names_poly.comp (fst M I)))
    threshold_scope_poly scope_feedback_advance_poly feedback_list_bound_poly
    (fun p i _=>scope_feedback_iterate_encoded p i)

theorem feedback_energy_poly : ComputableInPolyTime feedbackEnergy H encEnergy :=
  mixed_energy_poly.comp (scope_feedback_poly.prod id')

def feedbackModelDecide (p : ThresholdModel) : Option Bool :=
  (seededModelDecide p).orElse fun _=>rawBooleanDecide (feedbackEnergy (signPairNormalize p))

theorem feedback_model_decide_exact {p : ThresholdModel} {b : Bool} (hit : feedbackModelDecide p=some b) :
    b=true↔∃ s : Nat→Int,Ternary s ∧ energy p.1 s<p.2 := by
  cases h : seededModelDecide p with
  | some a => exact seeded_model_decide_exact (show seededModelDecide p=some b from by simpa [feedbackModelDecide,h] using hit)
  | none =>
    have out : rawBooleanDecide (feedbackEnergy (signPairNormalize p))=some b := by simpa [feedbackModelDecide,h] using hit
    exact (raw_boolean_decide_exact out).trans ((feedback_energy_exact _).trans (sign_pair_normalize_exact p).symm)

attribute [local irreducible] seededModelDecide feedbackEnergy signPairNormalize

theorem feedback_model_decide_poly : ComputableInPolyTime feedbackModelDecide H (encOption B) :=
  Recover.FourBoundary.or_else_poly seeded_model_decide_poly
    (raw_boolean_decide_poly.comp (feedback_energy_poly.comp sign_pair_normalize_poly))

#print axioms scope_feedback_candidate_poly
#print axioms scope_feedback_poly
#print axioms feedback_energy_poly
#print axioms feedback_model_decide_exact
#print axioms feedback_model_decide_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
