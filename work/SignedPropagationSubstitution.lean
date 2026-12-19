import PropagationRepair
import WitnessRepairIteration

/-! One pair of closures certifies a batch of signed variable substitutions. -/
namespace SignedPropagationSubstitution

open Cslib.Logic.PL Finset ForwardKnowledge PropagationRepair
open WitnessRepairIteration (active)

variable {V : Type} [DecidableEq V]

def signedValue (value flip : Bool) : Bool := if flip then !value else value

abbrev Substitution (V : Type) := V → V × Bool

def restore (s : Substitution V) (a : V → Bool) (v : V) : Bool :=
  signedValue (a (s v).1) (s v).2

def rename (s : Substitution V) (l : Literal V) : Literal V :=
  ((s l.1).1, signedValue l.2 (s l.1).2)

omit [DecidableEq V] in
private theorem eval_rename (s : Substitution V) (a : V → Bool) (l : Literal V) :
    Literal.eval a (rename s l) = Literal.eval (restore s a) l := by
  change (a (s l.1).1 == signedValue l.2 (s l.1).2) =
    (signedValue (a (s l.1).1) (s l.1).2 == l.2)
  cases a (s l.1).1 <;> cases l.2 <;> cases (s l.1).2 <;> rfl

omit [DecidableEq V] in
private theorem eval_rename_clause (s : Substitution V) (a : V → Bool) (c : Clause V) :
    Clause.eval a (c.map (rename s)) = Clause.eval (restore s a) c := by
  induction c with
  | nil => rfl
  | cons l tail ih => simp only [List.map_cons, Clause.eval_cons, eval_rename, ih]

def tautology (c : Clause V) : Bool := c.any fun l => c.contains (opposite l)

theorem tautology_true (c : Clause V) (a : V → Bool) (test : tautology c = true) :
    Clause.eval a c = true := by
  obtain ⟨l, original, pair⟩ := List.any_eq_true.mp test
  have flipped : opposite l ∈ c := by simpa using pair
  apply List.any_eq_true.mpr
  by_cases same : a l.1 = l.2
  · exact ⟨l, original, by simpa only [Literal.eval_eq_true_iff] using same⟩
  · refine ⟨opposite l, flipped, ?_⟩
    simp only [Literal.eval_eq_true_iff]
    cases h : a l.1 <;> cases p : l.2 <;> simp_all [opposite]

def rewrite (s : Substitution V) (f : CNF V) : CNF V :=
  (f.map fun c => c.map (rename s)).filter fun c => !tautology c

theorem rewrite_eval (s : Substitution V) (f : CNF V) (a : V → Bool) :
    (rewrite s f).eval a = f.eval (restore s a) := by
  apply Bool.eq_iff_iff.mpr
  rw [CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  constructor
  · intro result c member
    rw [← eval_rename_clause]
    cases h : tautology (c.map (rename s))
    · apply result
      exact List.mem_filter.mpr
        ⟨List.mem_map.mpr ⟨c, member, rfl⟩, by simp [h]⟩
    · exact tautology_true _ a h
  · intro original c used
    obtain ⟨raw, old, rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    rw [eval_rename_clause]
    exact original raw old

theorem rewrite_length (s : Substitution V) (f : CNF V) :
    (rewrite s f).length ≤ f.length := by
  unfold rewrite
  exact (List.length_filter_le _ _).trans (by simp)

theorem rewrite_width (s : Substitution V) (f : CNF V) (width : Nat)
    (bound : ∀ c ∈ f, c.length ≤ width) :
    ∀ c ∈ rewrite s f, c.length ≤ width := by
  intro c member
  obtain ⟨old, was, rfl⟩ := List.mem_map.mp (List.mem_filter.mp member).1
  simpa using bound old was

structure Probe (V : Type) where
  pivot : V
  low : Finset (Literal V)
  high : Finset (Literal V)

def probe (program : List (Rule (Literal V))) (x : V) : Probe V :=
  ⟨x, close program {(x, false)}, close program {(x, true)}⟩

def offset (p : Probe V) (v : V) : Option Bool :=
  if v = p.pivot then none
  else if (v, false) ∈ p.low ∧ (v, true) ∈ p.high then some false
  else if (v, true) ∈ p.low ∧ (v, false) ∈ p.high then some true
  else none

@[simp] theorem offset_pivot (p : Probe V) : offset p p.pivot = none := by
  simp [offset]

theorem offset_match (p : Probe V) (v : V) (flip : Bool) (h : offset p v = some flip) :
    (v, signedValue false flip) ∈ p.low ∧ (v, signedValue true flip) ∈ p.high := by
  unfold offset at h
  split at h
  · contradiction
  · split at h
    · obtain rfl := Option.some.inj h
      assumption
    · split at h
      · obtain rfl := Option.some.inj h
        assumption
      · contradiction

def mapping (p : Probe V) : Substitution V := fun v =>
  match offset p v with
  | none => (v, false)
  | some flip => (p.pivot, flip)

private theorem seed_models (f : CNF V) (a : V → Bool) (model : f.eval a = true)
    (x : V) (b : Bool) (atSeed : a x = b) :
    All (fun l : Literal V => a l.1 = l.2) (close (compile f) {(x, b)}) := by
  apply close_sound _ _ (compile_sound f a model)
  intro l hl
  obtain rfl := mem_singleton.mp hl
  exact atSeed

theorem relations_sound (f : CNF V) (x v : V) (flip : Bool)
    (found : offset (probe (compile f) x) v = some flip) (a : V → Bool) (model : f.eval a = true) :
    a v = signedValue (a x) flip := by
  obtain ⟨low, high⟩ := offset_match _ _ _ found
  cases h : a x
  · exact seed_models f a model x false h _ low
  · exact seed_models f a model x true h _ high

theorem model_fixed (f : CNF V) (x : V) (a : V → Bool) (model : f.eval a = true) :
    restore (mapping (probe (compile f) x)) a = a := by
  funext v
  cases found : offset (probe (compile f) x) v with
  | none => simp [restore, mapping, found, signedValue]
  | some flip =>
    have relation := relations_sound f x v flip found a model
    simp only [restore, mapping, found]
    exact relation.symm

theorem rewrite_sat (f : CNF V) (x : V) :
    (rewrite (mapping (probe (compile f) x)) f).Satisfiable ↔ f.Satisfiable := by
  constructor
  · rintro ⟨a, h⟩
    exact ⟨restore (mapping (probe (compile f) x)) a, rewrite_eval _ f a ▸ h⟩
  · rintro ⟨a, h⟩
    refine ⟨a, ?_⟩
    rw [rewrite_eval, model_fixed f x a h]
    exact h

theorem active_spec {f : CNF V} {v : V} :
    v ∈ active f ↔ ∃ c ∈ f, ∃ l ∈ c, l.1 = v := by
  simp [active, LocalWitnessRepair.scope]

def removed (f : CNF V) (p : Probe V) : Finset V :=
  (active f).filter fun v => (offset p v).isSome

theorem active_rewrite_subset (f : CNF V) (p : Probe V) (activePivot : p.pivot ∈ active f) :
    active (rewrite (mapping p) f) ⊆ active f \ removed f p := by
  intro v occurs
  obtain ⟨c, retained, lit, used, hv⟩ := active_spec.mp occurs
  obtain ⟨old, inF, rfl⟩ := List.mem_map.mp (List.mem_filter.mp retained).1
  obtain ⟨source, oldOcc, rfl⟩ := List.mem_map.mp used
  have original : source.1 ∈ active f := active_spec.mpr ⟨old, inF, source, oldOcc, rfl⟩
  have labels : (mapping p source.1).1 = v := hv
  cases choice : offset p source.1 with
  | none =>
    have eq : source.1 = v := by simpa [mapping, choice] using labels
    rw [← eq]
    exact mem_sdiff.mpr ⟨original, by simp [removed, choice]⟩
  | some flip =>
    have eq : p.pivot = v := by simpa [mapping, choice] using labels
    rw [← eq]
    exact mem_sdiff.mpr ⟨activePivot, by simp [removed]⟩

theorem contraction (f : CNF V) (p : Probe V) (activePivot : p.pivot ∈ active f) :
    (active (rewrite (mapping p) f)).card + (removed f p).card ≤ (active f).card := by
  have kept := card_le_card (active_rewrite_subset f p activePivot)
  have count := card_sdiff_add_card_eq_card (show removed f p ⊆ active f from filter_subset _ _)
  omega

end SignedPropagationSubstitution

#print axioms SignedPropagationSubstitution.rewrite_eval
#print axioms SignedPropagationSubstitution.relations_sound
#print axioms SignedPropagationSubstitution.rewrite_sat
#print axioms SignedPropagationSubstitution.contraction
