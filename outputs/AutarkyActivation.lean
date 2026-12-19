import AutarkySaturation
import AffinePeriodHardness

/-! Finding a prescribed literal's autarky remains hard on satisfiable inputs. -/
namespace AutarkyWidth

open Cslib Cslib.Complexity Cslib.Logic.PL Finset Turing.MultiTapeTM

def HasAutarkyWith (f : CNF Nat) (seed : Literal Nat) : Prop :=
  ∃ assigned : Finset Nat, ∃ a : Nat → Bool,
    assigned ⊆ f.vars.toFinset ∧ seed.1 ∈ assigned ∧ a seed.1 = seed.2 ∧ Autarky f assigned a

def activationSeed : Literal Nat := (original 1, true)

private def activationSource (f : CNF Nat) : CNF Nat :=
  AffinePeriodHardness.query (SupportBlindReduction.reduceThreeSAT f)

def activationQuery (f : CNF Nat) : CNF Nat := saturate (activationSource f)

theorem activationQuery_poly : ComputableInPolyTime activationQuery encCNF encCNF :=
  saturate_poly.comp (AffinePeriodHardness.query_polynomial.comp SupportBlindReduction.reduceThreeSAT_poly)

private theorem activationSource_sat (f : CNF Nat) : (activationSource f).Satisfiable :=
  AffinePeriodHardness.query_sat _

private theorem activationSource_no_empty (f : CNF Nat) (c : Clause Nat) (hc : c ∈ activationSource f) :
    c ≠ [] := by
  rintro rfl
  obtain ⟨a, model⟩ := activationSource_sat f
  have impossible := (CNF.eval_eq_true_iff _ _).mp model [] hc
  simp at impossible

theorem activationQuery_sat (f : CNF Nat) : (activationQuery f).Satisfiable := by
  obtain ⟨a, model⟩ := activationSource_sat f
  exact ⟨extend a false, saturate_lift _ a false model⟩

theorem activationQuery_width (f : CNF Nat) : ∀ c ∈ activationQuery f, c.length ≤ 3 :=
  saturate_width (activationSource f) (AffinePeriodHardness.query_width _)

theorem activationSeed_occurs (f : CNF Nat) : activationSeed.1 ∈ (activationQuery f).vars := by
  let row : Clause Nat := [(1, false), (0, true)]
  have guardRow : row ∈ activationSource f := List.mem_append_right _ (by simp [row])
  have renamed : Clause.relabel original row ∈ (activationSource f).relabel original :=
    List.mem_map.mpr ⟨row, guardRow, rfl⟩
  have present : Clause.relabel original row ∈ activationQuery f :=
    List.mem_append_left _ (List.mem_append_left _ renamed)
  exact CNF.mem_vars.mpr ⟨_, present, false, by simp [row, activationSeed, Clause.relabel]⟩

theorem activationQuery_correct (f : CNF Nat) :
    HasAutarkyWith (activationQuery f) activationSeed ↔ f ∈ ThreeSAT := by
  let source := activationSource f
  have activated : (∃ a, source.eval a = true ∧ a 1 = true) ↔ f ∈ ThreeSAT :=
    (AffinePeriodHardness.query_guard_true_iff _).trans (normalized_sat f)
  constructor
  · rintro ⟨assigned, a, subset, seed, value, safe⟩
    apply activated.mp
    have projected := autarky_project source (activationSource_no_empty f) subset ⟨_, seed⟩ safe
    exact ⟨a ∘ original, projected, value⟩
  · intro sat
    obtain ⟨a, model, selected⟩ := activated.mpr sat
    let e := extend a false
    have witness : (activationQuery f).eval e = true := saturate_lift source a false model
    exact ⟨(activationQuery f).vars.toFinset, e, fun _ h => h,
      List.mem_toFinset.mpr (activationSeed_occurs f), by simpa [e, activationSeed] using selected,
      model_autarky _ _ witness⟩

def ActivationPromise (f : CNF Nat) : Prop :=
  (∀ c ∈ f, c.length ≤ 3) ∧ f.Satisfiable ∧ activationSeed.1 ∈ f.vars

def ActivationLanguage : Set (CNF Nat) := {f | ActivationPromise f ∧ HasAutarkyWith f activationSeed}

theorem activationQuery_promise (f : CNF Nat) : ActivationPromise (activationQuery f) :=
  ⟨activationQuery_width f, activationQuery_sat f, activationSeed_occurs f⟩

theorem activation_npHard : NPHard encCNF ActivationLanguage := by
  have reduction : PolyTimeReducible encCNF encCNF ThreeSAT ActivationLanguage := by
    refine ⟨activationQuery, activationQuery_poly, fun f => ?_⟩
    exact ⟨fun sat => ⟨activationQuery_promise f, (activationQuery_correct f).mpr sat⟩,
      fun mem => (activationQuery_correct f).mp mem.2⟩
  exact ThreeSAT_npHard.trans reduction

abbrev ActivationInput := {f : CNF Nat // ActivationPromise f}

def encActivation : ActivationInput ↪ List Bool :=
  (Function.Embedding.subtype ActivationPromise).trans encCNF

theorem P_eq_NP_of_activation_solver (solver : ActivationInput → Bool)
    (runtime : ComputableInPolyTime solver encActivation encBool)
    (correct : ∀ f, solver f = true ↔ HasAutarkyWith f.val activationSeed)
    {Input : Type} (enc : Input ↪ List Bool) : P enc = NP enc := by
  let toQuery (f : CNF Nat) : ActivationInput := ⟨activationQuery f, activationQuery_promise f⟩
  have steps : ComputableInPolyTime toQuery encCNF encActivation := activationQuery_poly.of_enc_eq (fun _ => rfl)
  apply PvsNPNativeBridge.P_eq_NP_of_threeSAT_decider (solver ∘ toQuery) (runtime.comp steps) _ enc
  intro f
  exact (correct (toQuery f)).trans (activationQuery_correct f)

end AutarkyWidth

#print axioms AutarkyWidth.activationQuery_sat
#print axioms AutarkyWidth.activationQuery_correct
#print axioms AutarkyWidth.activation_npHard
#print axioms AutarkyWidth.P_eq_NP_of_activation_solver
