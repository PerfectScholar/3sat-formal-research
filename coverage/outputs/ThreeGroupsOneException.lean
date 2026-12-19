import FourColumnEscapeScope
import BicliqueSelective

/-! Definitions of the frozen four columns and of the audited escape statuses.
The coverage hypotheses below are propositions, not axioms or claimed theorems. -/
namespace CanonicalResidual.Coverage.ThreeGroupsOneException

open Cslib.Logic.PL Cslib.Complexity SemanticSupport ProjectionWidth ConflictTransversal
open ConflictTransversal.ClassRelaxation
open ChoiceCapacity.Transversal.Deficit.BundleSelection

abbrev Formula := CNF Nat

def Domain (f : Formula) : Prop := ChoiceLearning.Fixed 1 f ∧ ChoiceRelaxation.solve 1 f = none

/-- Shape and a successful grouping are prerequisites, not a column hit. -/
def BundleEntry (f : Formula) (q : Input) : Prop :=
  Shape q ∧ wellGrouped q = true ∧ (HasTransversal q.1 ↔ f.Satisfiable)

structure View where
  source : Formula
  bundle : Input → Prop
  exactBundle : ∀ q, bundle q → BundleEntry source q

def OriginalBundle (f : Formula) (q : Input) : Prop :=
  DirectRecognition.blockedBase f = false ∧
    DirectRecognition.recognize (directGraph f) = some q ∧ wellGrouped q = true

/-- Original rows, slots and conflicts, with the actual direct recognizer. -/
def original (f : Formula) : View where
  source := f
  bundle := OriginalBundle f
  exactBundle := by
    intro q h
    obtain ⟨live,hit,grouped⟩ := h
    obtain ⟨same,shape⟩ := DirectRecognition.recognized_shape hit
    have base : (BinaryAffine.binaryCore f).Satisfiable := by
      by_contra no
      rw [(DirectRecognition.base_blocked_iff f).mpr no] at live
      contradiction
    exact ⟨shape,grouped,same ▸ direct_exact f base⟩

/-- For an existing rewrite whose concrete output is a labeled CNF. -/
def labeledView (f : Formula) (shape : Shape (labeled f)) : View where
  source := f
  bundle q := q = labeled f ∧ wellGrouped q = true
  exactBundle := by
    rintro q ⟨rfl,h⟩
    exact ⟨shape,h,encode_exact f⟩

def SupportPass (q : Input) : Prop :=
  (Support.normalize (family q)).all (fun a => !a.2.isEmpty) = true

def PairPass (q : Input) : Prop := (PairClosure.prepare (family q)).all PairClosure.passes = true

def PairReject (q : Input) : Prop :=
  ∃ b ∈ PairClosure.prepare (family q), PairClosure.passes b = false

def AnchorReject (q : Input) : Prop :=
  ∃ b ∈ PairClosure.prepare (family q), PairClosure.Anchor.reject b = true

def table (f : Formula) : Formula := (ChoiceLearning.context f).1
def liveRows (f : Formula) : Formula := PinnedChoices.trim (table f) [] (ChoiceLearning.context f).2
def pool (f : Formula) := ChoicePair.options (liveRows f).zipIdx

def WholeTableSingle (f : Formula) : Prop :=
  ∃ e : ChoiceRelaxation.Exception,
    ChoiceRelaxation.exceptions (table f) (ChoiceMatching.tags (table f) (pool f)) = [e] ∧
      e.1.2 = e.2.2

inductive Column where
  | localCompatibility | anchorCapacity | affine | oneException
  deriving DecidableEq

def InColumn (v : View) : Column → Prop
  | .localCompatibility => ∃ q, v.bundle q ∧ SupportPass q ∧ PairReject q
  | .anchorCapacity => ∃ q, v.bundle q ∧ PairPass q ∧ AnchorReject q
  | .affine => AffineCertificate.rejects v.source = true
  | .oneException => WholeTableSingle v.source

def Covered (v : View) : Prop := ∃ c, InColumn v c

def BundleInapplicable (v : View) : Prop := ¬ ∃ q, v.bundle q

theorem excluded_local_of_pair_pass {q : Input} (pass : PairPass q) : ¬ PairReject q := by
  rintro ⟨b,seen,no⟩
  exact Bool.false_ne_true (no.symm.trans (List.all_eq_true.mp pass b seen))

theorem local_sound {v : View} (hit : InColumn v .localCompatibility) : ¬ v.source.Satisfiable := by
  obtain ⟨q,hq,_,b,hb,no⟩ := hit
  obtain ⟨shape,grouped,exactSource⟩ := v.exactBundle q hq
  have unique : ((family q).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup q
  intro sat
  have models := (PairClosure.prepare_exact unique).mp
    ((family_exact shape grouped).mpr (exactSource.mpr sat))
  exact Bool.false_ne_true (no.symm.trans (PairClosure.passes_of_satisfies (models b hb)))

theorem anchor_sound {v : View} (hit : InColumn v .anchorCapacity) : ¬ v.source.Satisfiable := by
  obtain ⟨q,hq,_,b,hb,no⟩ := hit
  obtain ⟨shape,grouped,exactSource⟩ := v.exactBundle q hq
  have unique : ((family q).map Prod.fst).Nodup := by
    simpa [family,Function.comp_def] using groups_nodup q
  intro sat
  have models := (PairClosure.prepare_exact unique).mp
    ((family_exact shape grouped).mpr (exactSource.mpr sat))
  exact PairClosure.Anchor.reject_sound no (models b hb)

theorem affine_sound {v : View} (hit : InColumn v .affine) : ¬ v.source.Satisfiable :=
  AffineCertificate.rejects_sound hit

theorem single_certificate {f : Formula} (hit : WholeTableSingle f) :
    ∃ e, ChoiceRelaxation.Certificate (table f) (pool f) e := by
  obtain ⟨e,one,same⟩ := hit
  exact ⟨e,ChoiceRelaxation.certificate_of_exception one same⟩

theorem single_reaches_matcher {f : Formula} (hit : WholeTableSingle f) :
    ∃ b, ChoiceRelaxation.attempt (table f) (liveRows f) = some b := by
  obtain ⟨e,one,same⟩ := hit
  unfold pool at one
  simp [ChoiceRelaxation.attempt,ChoiceRelaxation.checked,ChoiceRelaxation.singleton,
    ChoiceRelaxation.build,one,same]

/-- The conclusion is one of the reviewed fidelity modes. They are not
interchangeable: fanout preserves selections, not full CNF assignments. -/
inductive Faithful (f g : Formula) : Prop
  | sourceVariables (base : Nat) (scope : ∀ v ∈ f.vars, v < base)
      (project : ∀ a : Nat → Bool, f.eval a = true ↔
        ∃ w : Nat → Bool, (∀ v < base, w v = a v) ∧ g.eval w = true)
  | sourceChoices (carry : Vertex → Nat) (base : Nat)
      (scope : ∀ v ∈ (directGraph f).1.flatten, carry v < base)
      (live : (BinaryAffine.binaryCore f).Satisfiable)
      (project : ∀ sel : Vertex → Bool,
        Meets sel (directGraph f).1 ∧ Independent sel (directGraph f).2 ↔
          ∃ w : Nat → Bool, (∀ v, carry v < base → w (carry v) = sel v) ∧ g.eval w = true)

theorem faithful_sat {f g : Formula} (h : Faithful f g) : g.Satisfiable ↔ f.Satisfiable := by
  cases h with
  | sourceVariables base scope project =>
    constructor
    · rintro ⟨w,model⟩
      exact ⟨w,(project w).mpr ⟨w,fun _ _ => rfl,model⟩⟩
    · rintro ⟨a,model⟩
      obtain ⟨w,_,out⟩ := (project a).mp model
      exact ⟨w,out⟩
  | sourceChoices carry base scope live project =>
    rw [← direct_exact f live]
    constructor
    · rintro ⟨w,model⟩
      exact ⟨fun v => w (carry v),(project _).mpr ⟨w,fun _ _ => rfl,model⟩⟩
    · rintro ⟨a,model⟩
      obtain ⟨w,_,out⟩ := (project a).mp model
      exact ⟨w,out⟩

structure Version where
  rewrite : Formula → View → Prop
  rewriteFaithful : ∀ f v, rewrite f v → Faithful f v.source
  coreAnswered : Formula → Prop
  auditComplete : Formula → Prop

def OriginalEscape (f : Formula) : Prop := Domain f ∧ ¬ Covered (original f)

def RewriteCovered (version : Version) (f : Formula) : Prop :=
  ∃ v, version.rewrite f v ∧ Covered v

def FalseEscape (version : Version) (f : Formula) : Prop :=
  OriginalEscape f ∧ RewriteCovered version f

/-- Absence is relative to the stated, audited rules. An unfinished audit
cannot be used as a certificate of absence. -/
def TrueEscape (version : Version) (f : Formula) : Prop :=
  OriginalEscape f ∧ version.auditComplete f ∧ ¬ RewriteCovered version f ∧ ¬ version.coreAnswered f

def Pending (version : Version) (f : Formula) : Prop :=
  OriginalEscape f ∧ ¬ version.auditComplete f ∧ ¬ RewriteCovered version f

/-- An answer from the core need not itself witness any of the four columns. -/
def CoreOnlyEscape (version : Version) (f : Formula) : Prop :=
  OriginalEscape f ∧ version.coreAnswered f ∧ ¬ RewriteCovered version f

/-- Open claims. Neither is assumed or proved below. -/
def OriginalCoverageHypothesis : Prop := ∀ f, Domain f → Covered (original f)

def RewriteCoverageHypothesis (version : Version) : Prop :=
  ∀ f, Domain f → Covered (original f) ∨ RewriteCovered version f

def fanoutCNF (f : Formula) : Formula :=
  ConflictFanout.compiled (ConflictFanout.named (directGraph f))

/-- Registry of the reviewed rewrite entry points. `Covered` must still be
proved on the resulting view for the rewrite to count as classification. -/
inductive KnownRewrite : Formula → View → Prop
  | biclique {f g} (hit : BicliqueAuto.make f = some g) :
      KnownRewrite f (labeledView g (BicliqueAuto.make_correct hit).1)
  | selective {f g} (hit : BicliqueAuto.Selective.make f = some g) :
      KnownRewrite f (labeledView g (BicliqueAuto.Selective.shape hit))
  | fanout {f} (fixed : ChoiceLearning.Fixed 1 f) (live : (BinaryAffine.binaryCore f).Satisfiable) :
      KnownRewrite f (labeledView (fanoutCNF f) (ConflictFanout.fixed_shape fixed))

theorem known_rewrite_faithful {f : Formula} {v : View} (h : KnownRewrite f v) :
    Faithful f v.source := by
  cases h with
  | biclique hit =>
    exact .sourceVariables _ (fun _ h => BicliqueAuto.base_bound h) (BicliqueAuto.make_correct hit).2
  | selective hit =>
    exact .sourceVariables _ (fun _ h => BicliqueAuto.base_bound h)
      (BicliqueAuto.Selective.exact_projection hit)
  | fanout fixed live =>
    refine .sourceChoices ConflictFanout.name (ConflictFanout.baseOf (ConflictFanout.named (directGraph f))) ?_ live ?_
    · intro v inG
      exact ConflictFanout.port_old _ (by
        change ConflictFanout.name v ∈ ((directGraph f).1.map (List.map ConflictFanout.name)).flatten
        rw [← List.map_flatten]
        exact List.mem_map_of_mem inG)
    · exact ConflictFanout.model_on_options _ (ConflictFanout.direct_noLoops _)

/-- The chosen policy includes an input-dependent cap. This states known
certified answers, not a fixed polynomial bound. -/
inductive KnownCoreHit (f : Formula) (b : Bool) : Prop
  | direct (cap : Nat) (hit : DirectRecognition.normalizedSolve cap f = some b)
  | biclique (cap : Nat) (hit : BicliqueAuto.normalizedSolve cap f = some b)
  | selective (cap : Nat) (hit : BicliqueAuto.Selective.solve cap (ChoiceLearning.prepareThree 1 f) = some b)
  | fanout (cap : Nat) (hit : ConflictFanout.query cap f = some b)

theorem known_core_sound {f : Formula} {b : Bool} (h : KnownCoreHit f b) : b = true ↔ f ∈ ThreeSAT := by
  cases h with
  | direct _ hit => exact DirectRecognition.normalized_sound hit
  | biclique _ hit => exact BicliqueAuto.normalized_sound hit
  | selective _ hit => exact BicliqueAuto.Selective.normalized_sound hit
  | fanout _ hit => exact ConflictFanout.query_sound hit

def AcceptedCoreAnswer (f : Formula) : Prop := ∃ b, KnownCoreHit f b

def current (audited : Formula → Prop) : Version where
  rewrite := KnownRewrite
  rewriteFaithful := fun _ _ => known_rewrite_faithful
  coreAnswered := AcceptedCoreAnswer
  auditComplete := audited

theorem accepted_core_total (f : Formula) : AcceptedCoreAnswer f := by
  obtain ⟨cap,b,hit,_⟩ := FourColumnEscapeScope.every_source_has_verified_adaptive_cap_route f
  exact ⟨b,.fanout cap hit⟩

/-- Only the escape policy is discharged. This says nothing about whether a
rewrite enters one of the four columns. -/
theorem no_true_escape_current (audited : Formula → Prop) (f : Formula) :
    ¬ TrueEscape (current audited) f := fun h => h.2.2.2 (accepted_core_total f)

theorem four_row_original_escape : OriginalEscape FourColumnDisjointExceptions.formula := by
  refine ⟨⟨FourColumnDisjointExceptions.fixed_366,FourColumnDisjointExceptions.actual_368⟩,?_⟩
  have known {q : Input} (h : (original FourColumnDisjointExceptions.formula).bundle q) :
      q = FourColumnDisjointExceptions.input :=
    Option.some.inj (h.2.1.symm.trans FourColumnDisjointExceptions.actual_direct_input)
  rintro ⟨c,h⟩
  cases c with
  | localCompatibility =>
    obtain ⟨q,hq,_,bad⟩ := h
    have eq := known hq
    subst q
    exact excluded_local_of_pair_pass FourColumnDisjointExceptions.direct_columns.2.1 bad
  | anchorCapacity =>
    obtain ⟨q,hq,_,b,seen,yes⟩ := h
    have eq := known hq
    subst q
    have on := List.any_eq_true.mpr ⟨b,seen,yes⟩
    exact Bool.false_ne_true (FourColumnDisjointExceptions.direct_columns.2.2.symm.trans on)
  | affine => exact Bool.false_ne_true (FourColumnDisjointExceptions.actual_affine_column.symm.trans h)
  | oneException =>
    obtain ⟨e,one,_⟩ := h
    have len := congrArg List.length one
    change (ChoiceRelaxation.exceptions (table _) (ChoiceMatching.tags (table _) (pool _))).length = 1 at len
    have two := FourColumnDisjointExceptions.actual_exception_count
    change (ChoiceRelaxation.exceptions (table _) (ChoiceMatching.tags (table _) (pool _))).length = 2 at two
    exact (by decide : (2 : Nat) ≠ 1) (two.symm.trans len)

theorem four_row_core_hit : KnownCoreHit FourColumnDisjointExceptions.formula true :=
  .direct 0 FourColumnDisjointExceptions.four_row_core_answers

theorem k33_no_original_bundle : BundleInapplicable (original K33.formula) := by
  rintro ⟨q,h⟩
  have no := (DirectRecognition.none_iff _).mpr K33.escape.2.2
  have missing : (none : Option Input) ≠ some q := by simp
  exact missing (no.symm.trans h.2.1)

end CanonicalResidual.Coverage.ThreeGroupsOneException

#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.local_sound
#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.known_rewrite_faithful
#print axioms CanonicalResidual.Coverage.ThreeGroupsOneException.no_true_escape_current
