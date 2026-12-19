
import BicliqueCoverageCap
import ResidualSemanticSupportChoiceRelaxationNative

namespace CanonicalResidual.Coverage.EffectiveHandoff

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open ConflictTransversal ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit SemanticSupport

abbrev C := encCNF
abbrev O := encOption encBool
abbrev Q := ClassRelaxation.encInput
abbrev A := encList O

/-- Uniform nonadaptive batching. The producer's machine must write the entire
list, not just individual queries or their indices. The merger may use the
residual and all answers. The contract is only required on the unanswered
normalized residuals, including the empty batch when permitted. -/
structure Batch (front : CNF Nat → Option Bool) (cap : Nat) where
  produce : CNF Nat → List Input
  merge : CNF Nat × List (Option Bool) → Bool
  produce_poly : ComputableInPolyTime produce C (encList Q)
  merge_poly : ComputableInPolyTime merge (encPair C A) encBool
  promise : ∀ r, ChoiceLearning.Fixed 1 r → front r = none →
    ∀ q ∈ produce r, Shape q ∧ within q cap = true
  faithful : ∀ r, ChoiceLearning.Fixed 1 r → front r = none →
    ∀ answer : Input → Option Bool,
      (∀ q ∈ produce r, ∃ b, answer q = some b ∧ (b = true ↔ HasTransversal q.1)) →
      (merge (r,(produce r).map answer) = true ↔ r.Satisfiable)

theorem core_certified {cap : Nat} {q : Input}
    (p : Shape q ∧ within q cap = true) :
    ∃ b, HallProbe.Induced.solveTrim cap q = some b ∧
      (b = true ↔ HasTransversal q.1) := by
  obtain ⟨b,hit⟩ := (BicliqueRelay.core_returns_iff q p.1 cap).mpr p.2
  refine ⟨b,hit,?_⟩
  rw [HallProbe.Induced.solveTrim_same p.1,← HallProbe.solve_same p.1] at hit
  exact HallProbe.solve_exact p.1 hit

def finish {front : CNF Nat → Option Bool} {cap : Nat} (h : Batch front cap) (r : CNF Nat) : Bool :=
  (front r).elim (h.merge (r,(h.produce r).map (HallProbe.Induced.solveTrim cap))) id

theorem finish_correct {front : CNF Nat → Option Bool} {cap : Nat} (h : Batch front cap)
    (front_sound : ∀ r b, front r = some b → (b = true ↔ r.Satisfiable))
    {r : CNF Nat} (fixed : ChoiceLearning.Fixed 1 r) :
    finish h r = true ↔ r.Satisfiable := by
  cases flag : front r with
  | some b => simpa only [finish,flag,Option.elim_some,id_eq] using front_sound r b flag
  | none =>
    simpa only [finish,flag,Option.elim_none] using
      h.faithful r fixed flag _ (fun q qIn => core_certified (h.promise r fixed flag q qIn))

theorem finish_poly {front : CNF Nat → Option Bool} {cap : Nat} (h : Batch front cap)
    (front_poly : ComputableInPolyTime front C O) : ComputableInPolyTime (finish h) C encBool := by
  have mapped : ComputableInPolyTime
      (fun r => (h.produce r).map (HallProbe.Induced.solveTrim cap)) C A :=
    (ComputableInPolyTime.map (HallProbe.Induced.solveTrim_poly cap)).comp h.produce_poly
  have fallback := h.merge_poly.comp ((id' (encIn := C)).prod mapped)
  apply (optionElimWithInput (body := fun (_ : CNF Nat) (b : Bool) => b)
    front_poly fallback (snd C encBool)).of_enc_eq
  intro r
  cases flag : front r <;> simp [finish,flag]

/-- A batch that truly closes the fixed-cap residual gap yields a polynomial
bit-time decider for unrestricted 3-SAT. No assumed time bound on a particular
successful run can replace the uniform producer and merger above. -/
theorem threeSAT_of_batch {front : CNF Nat → Option Bool} {cap : Nat} (h : Batch front cap)
    (front_poly : ComputableInPolyTime front C O)
    (front_sound : ∀ r b, front r = some b → (b = true ↔ r.Satisfiable)) :
    ∃ decideFormula : CNF Nat → Bool, ComputableInPolyTime decideFormula C encBool ∧
      ∀ f, decideFormula f = true ↔ f ∈ ThreeSAT :=
  ⟨finish h ∘ ChoiceLearning.prepareThree 1,
    (finish_poly h front_poly).comp (ChoiceLearning.prepareThree_poly 1),
    fun f => (finish_correct h front_sound (ChoiceLearning.prepareThree_fixed 1 f)).trans
      (ChoiceLearning.prepareThree_exact 1 f)⟩

theorem collapse_for_368 {cap : Nat} (h : Batch (ChoiceRelaxation.solve 1) cap)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc := by
  obtain ⟨decideFormula,poly,correct⟩ :=
    threeSAT_of_batch h (ChoiceRelaxation.solve_poly 1)
      (fun _ _ hit => ChoiceRelaxation.solve_sound hit)
  exact PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider decideFormula poly correct enc

private def yesQuery : Input := labeled ([] : CNF Nat)
private def noQuery : Input := labeled ([[]] : CNF Nat)

private theorem yesQuery_cap : Shape yesQuery ∧ within yesQuery 1 = true :=
  ⟨labeled_shape _ (by simp) (by simp [CNF.vars]), by decide +kernel⟩

private theorem noQuery_cap : Shape noQuery ∧ within noQuery 1 = true :=
  ⟨labeled_shape _ (by simp) (by simp [CNF.vars]), by decide +kernel⟩

private theorem yesQuery_yes : HasTransversal yesQuery.1 :=
  (encode_exact _).mpr ⟨fun _ => false, rfl⟩

private theorem noQuery_no : ¬ HasTransversal noQuery.1 := by
  rw [show noQuery.1 = ConflictTransversal.encode ([[]] : CNF Nat) from rfl,encode_exact]
  rintro ⟨_,h⟩
  cases h

private def singleAnswer (p : CNF Nat × List (Option Bool)) : Bool :=
  (p.2.headD none).getD false

private theorem singleAnswer_poly : ComputableInPolyTime singleAnswer (encPair C A) encBool := by
  have head := listHeadDWithInput (snd C A) (const (encOut := O) none)
  apply (optionElimWithInput (body := fun (_ : CNF Nat × List (Option Bool)) (b : Bool) => b)
    head (const false) (snd (encPair C A) encBool)).of_enc_eq
  intro p
  unfold singleAnswer
  cases p.2.headD none <;> rfl

/-- The decision-only converse. It presolves the residual and sends one of two
constant queries. This does not encode, lift, or preserve source assignments. -/
private def batch_of_decider (front : CNF Nat → Option Bool) (dec : CNF Nat → Bool)
    (poly : ComputableInPolyTime dec C encBool) (exactDec : ∀ f, dec f = true ↔ f ∈ ThreeSAT) :
    Batch front 1 where
  produce r := if dec r then [yesQuery] else [noQuery]
  merge := singleAnswer
  produce_poly := poly.ite (const [yesQuery]) (const [noQuery])
  merge_poly := singleAnswer_poly
  promise := by
    intro r _ _ q mem
    cases seen : dec r
    · have eq : q = noQuery := by simpa [seen] using mem
      exact eq ▸ noQuery_cap
    · have eq : q = yesQuery := by simpa [seen] using mem
      exact eq ▸ yesQuery_cap
  faithful := by
    intro r fixed _ ans correct
    have sat : dec r = true ↔ r.Satisfiable := (exactDec r).trans <| by
      change ((∀ c ∈ r, c.length ≤ 3) ∧ r.Satisfiable) ↔ r.Satisfiable
      exact and_iff_right fixed.1
    cases seen : dec r
    · obtain ⟨b,hit,cert⟩ := correct noQuery (by simp [seen])
      simpa [seen,hit,singleAnswer] using cert.trans
        (iff_of_false noQuery_no (fun yes => Bool.false_ne_true (seen.symm.trans (sat.mpr yes))))
    · obtain ⟨b,hit,cert⟩ := correct yesQuery (by simp [seen])
      simpa [seen,hit,singleAnswer] using cert.trans
        (iff_of_true yesQuery_yes (sat.mp seen))

/-- Even allowing an arbitrary fixed cap does not weaken the decision-only
condition compared with a polynomial 3-SAT decider. The converse uses cap one. -/
theorem batch_iff_threeSAT : (∃ cap, Nonempty (Batch (ChoiceRelaxation.solve 1) cap)) ↔
    ∃ dec : CNF Nat → Bool, ComputableInPolyTime dec C encBool ∧
      ∀ f, dec f = true ↔ f ∈ ThreeSAT := by
  constructor
  · rintro ⟨_,⟨h⟩⟩
    exact threeSAT_of_batch h (ChoiceRelaxation.solve_poly 1)
      (fun _ _ hit => ChoiceRelaxation.solve_sound hit)
  · rintro ⟨dec,poly,correct⟩
    exact ⟨1,⟨batch_of_decider _ dec poly correct⟩⟩

end CanonicalResidual.Coverage.EffectiveHandoff

#print axioms CanonicalResidual.Coverage.EffectiveHandoff.threeSAT_of_batch
#print axioms CanonicalResidual.Coverage.EffectiveHandoff.collapse_for_368
#print axioms CanonicalResidual.Coverage.EffectiveHandoff.batch_iff_threeSAT
