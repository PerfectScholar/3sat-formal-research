import CoverageBoxV2Minimal
import EffectiveHandoff

namespace CanonicalResidual.Coverage.MinimalBoxBridge

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SemanticSupport
open BoundaryPeel (Smaller)
open EffectiveHandoff (C O)
open ThreeGroupsOneException (Formula Domain)

def Missing (known : Formula → Prop) (f : Formula) : Prop :=
  Domain f ∧ ¬ known f

def MinimalMissing (known : Formula → Prop) (f : Formula) : Prop :=
  Missing known f ∧ ∀ g, Smaller g f → ¬ Missing known g

theorem minimal_v2_iff (cap : Nat) (f : Formula) :
    MinimalMissing (CoverageBoxV2.Inside cap) f ↔ CoverageBoxV2.MinimalOutside cap f :=
  Iff.rfl

def Reached (known : Formula → Prop) (f : Formula) : Prop :=
  (∃ b, ChoiceRelaxation.solve 1 f = some b) ∨ known f

def CanSplit (known : Formula → Prop) (f : Formula) : Prop :=
  ∃ l r, Smaller l f ∧ Smaller r f ∧ ChoiceLearning.Fixed 1 l ∧ ChoiceLearning.Fixed 1 r ∧
    (Reached known l → Reached known r → known f)

theorem smaller_reached {known : Formula → Prop} {f g : Formula}
    (m : MinimalMissing known f) (less : Smaller g f) (fixed : ChoiceLearning.Fixed 1 g) :
    Reached known g := by
  cases report : ChoiceRelaxation.solve 1 g with
  | some b => exact Or.inl ⟨b, report⟩
  | none =>
    exact Or.inr (Classical.byContradiction fun missed => m.2 g less ⟨⟨fixed, report⟩, missed⟩)

theorem covers_domain_of_minimal_split {known : Formula → Prop}
    (split : ∀ f, MinimalMissing known f → CanSplit known f) :
    ∀ f, Domain f → known f := by
  intro f domain
  by_contra miss
  obtain ⟨small, minimal⟩ := BoundaryPeel.exists_minimal (Missing known) ⟨f, domain, miss⟩
  obtain ⟨l, r, ltL, ltR, fixedL, fixedR, glue⟩ := split small minimal
  exact minimal.1.2 (glue (smaller_reached minimal ltL fixedL) (smaller_reached minimal ltR fixedR))

/-- A structural argument excluding minimal escapes can use any construction. -/
theorem covers_domain_iff_no_minimal {known : Formula → Prop} :
    (∀ f, Domain f → known f) ↔ (∀ f, ¬ MinimalMissing known f) := by
  constructor
  · exact fun covers f minimal => minimal.1.2 (covers f minimal.1.1)
  · intro closed f domain
    by_contra miss
    obtain ⟨g, minimal⟩ := BoundaryPeel.exists_minimal (Missing known) ⟨f, domain, miss⟩
    exact closed g minimal

/-- Each future box supplies one executable procedure and its cost bound.
Its obligation is restricted to the residuals passed on by #368. -/
structure Procedure where
  known : Formula → Prop
  run : Formula → Option Bool
  run_poly : ComputableInPolyTime run C O
  sound : ∀ {f b}, Domain f → run f = some b → (b = true ↔ f.Satisfiable)
  answers_known : ∀ {f}, Domain f → known f → ∃ b, run f = some b

def finish (box : Procedure) (f : Formula) : Bool :=
  (ChoiceRelaxation.solve 1 f).elim ((box.run f).getD false) id

theorem finish_correct {box : Procedure} (covers : ∀ f, Domain f → box.known f)
    {f : Formula} (fixed : ChoiceLearning.Fixed 1 f) :
    finish box f = true ↔ f.Satisfiable := by
  cases report : ChoiceRelaxation.solve 1 f with
  | some b => simpa [finish, report] using ChoiceRelaxation.solve_sound report
  | none =>
    have domain : Domain f := ⟨fixed, report⟩
    obtain ⟨b, hit⟩ := box.answers_known domain (covers f domain)
    simpa [finish, report, hit] using box.sound domain hit

theorem finish_poly (box : Procedure) : ComputableInPolyTime (finish box) C encBool := by
  have fallback : ComputableInPolyTime (fun f => (box.run f).getD false) C encBool := by
    apply (optionElimWithInput (body := fun (_ : Formula) (b : Bool) => b)
      box.run_poly (const false) (snd C encBool)).of_enc_eq
    intro f
    cases box.run f <;> rfl
  apply (optionElimWithInput (body := fun (_ : Formula) (b : Bool) => b)
    (ChoiceRelaxation.solve_poly 1) fallback (snd C encBool)).of_enc_eq
  intro f
  cases report : ChoiceRelaxation.solve 1 f <;> simp [finish, report]

theorem P_eq_NP_of_no_minimal_escape (box : Procedure)
    (closed : ∀ f, ¬ MinimalMissing box.known f)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  ChoiceLearning.P_eq_NP_of_fixed_solver 1 (finish box) (finish_poly box)
    (fun _ fixed => finish_correct (covers_domain_iff_no_minimal.mpr closed) fixed) enc

private theorem fallback_poly {first next : Formula → Option Bool}
    (first_poly : ComputableInPolyTime first C O) (next_poly : ComputableInPolyTime next C O) :
    ComputableInPolyTime (fun f => (first f).orElse (fun _ => next f)) C O := by
  apply (optionElimWithInput (body := fun (_ : Formula) (b : Bool) => some b)
    first_poly next_poly ((optionSome encBool).comp (snd C encBool))).of_enc_eq
  intro f
  cases first f <;> simp

/-- Adding one fixed polynomial-time method preserves all old coverage and
charges both methods even on inputs where the first one declines. -/
def addMethod (box : Procedure) (extra : Formula → Option Bool)
    (extra_poly : ComputableInPolyTime extra C O)
    (extra_sound : ∀ {f b}, Domain f → extra f = some b → (b = true ↔ f.Satisfiable)) :
    Procedure where
  known f := box.known f ∨ ∃ b, extra f = some b
  run f := (box.run f).orElse (fun _ => extra f)
  run_poly := fallback_poly box.run_poly extra_poly
  sound := by
    intro f b domain hit
    cases first : box.run f with
    | none => exact extra_sound domain (by simpa [first] using hit)
    | some a =>
      have same : a = b := by simpa [first] using hit
      exact same ▸ box.sound domain first
  answers_known := by
    intro f domain known
    cases first : box.run f with
    | some a => exact ⟨a, by simp⟩
    | none =>
      rcases known with old | added
      · obtain ⟨b, hit⟩ := box.answers_known domain old
        simp [first] at hit
      · obtain ⟨b, hit⟩ := added
        exact ⟨b, by simp [hit]⟩

theorem P_eq_NP_of_minimal_split (box : Procedure)
    (split : ∀ f, MinimalMissing box.known f → CanSplit box.known f)
    {X : Type} (enc : X ↪ List Bool) : P enc = NP enc :=
  ChoiceLearning.P_eq_NP_of_fixed_solver 1 (finish box) (finish_poly box)
    (fun _ fixed => finish_correct (covers_domain_of_minimal_split split) fixed) enc

theorem frozen_box_split_fails :
    ¬ (∀ f, MinimalMissing (CoverageBoxV2.Inside CoverageBoxV2.auditCap) f →
      CanSplit (CoverageBoxV2.Inside CoverageBoxV2.auditCap) f) := by
  intro split
  obtain ⟨f, escaped⟩ := CoverageBoxV2.exists_outside
  exact escaped.2 (covers_domain_of_minimal_split split f escaped.1)

end CanonicalResidual.Coverage.MinimalBoxBridge

#print axioms CanonicalResidual.Coverage.MinimalBoxBridge.P_eq_NP_of_minimal_split
#print axioms CanonicalResidual.Coverage.MinimalBoxBridge.P_eq_NP_of_no_minimal_escape
