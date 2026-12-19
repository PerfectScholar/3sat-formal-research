import SignedImplicationHull
import CslibFrontier.Logics.Propositional.CNF.TwoCNF

/-! The affine hull of 2-CNF, expressed in its original Boolean variables. -/

namespace TwoCNFAffineHull

open AffinePivotDefect (F₂ bit_cases)
open Cslib.Logic.PL SignedImplication AffineSubspace
open ImplicationAffineHull (Respects)

variable {V : Type}

def graph (f : CNF V) : Graph (Literal V) where
  opposite := Std.Sat.Literal.negate
  involution := negate_negate
  edge := f.Implies
  contrapositive step := step.negate

def literalBit (x : V → F₂) (a : Literal V) : F₂ :=
  if a.2 then x a.1 else 1 - x a.1

def decode (x : V → F₂) : V → Bool := fun v => decide (x v = 1)

def bits (σ : V → Bool) : V → F₂ := fun v => if σ v then 1 else 0

@[simp] theorem decode_bits (σ : V → Bool) : decode (bits σ) = σ := by
  funext v
  cases h : σ v <;> simp [decode, bits, h]

theorem literal_truth (x : V → F₂) (a : Literal V) :
    literalBit x a = 1 ↔ decode x a.1 = a.2 := by
  obtain ⟨v, s⟩ := a
  rcases bit_cases (x v) with h | h <;> cases s <;> simp [literalBit, decode, h]

theorem literal_opposites (f : CNF V) (x : V → F₂) :
    OppositeValues (graph f) (literalBit x) := by
  rintro ⟨v, s⟩
  cases s <;> simp [literalBit, graph, Std.Sat.Literal.negate]

theorem equality_row (x : V → F₂) (a b : Literal V) :
    literalBit x a = literalBit x b ↔
      x a.1 + x b.1 = if a.2 = b.2 then 0 else 1 := by
  obtain ⟨v, s⟩ := a
  obtain ⟨w, t⟩ := b
  cases s <;> cases t <;> rcases bit_cases (x v) with hv | hv <;>
    rcases bit_cases (x w) with hw | hw <;>
    simp [literalBit, hv, hw] <;> decide

theorem forced_row (x : V → F₂) (a : Literal V) :
    literalBit x a = 0 ↔ x a.1 = if a.2 then 0 else 1 := by
  obtain ⟨v, s⟩ := a
  cases s <;> rcases bit_cases (x v) with hv | hv <;>
    simp [literalBit, hv]

theorem model_to_graph (f : CNF V) (x : V → F₂) (sat : f.eval (decode x) = true) :
    Model (graph f) (literalBit x) :=
  ⟨literal_opposites f x, fun a b step active => (literal_truth x b).mpr
    (CNF.Implies.eval sat step ((literal_truth x a).mp active))⟩

private theorem unit_edge (f : CNF V) (a : Literal V) (present : [a] ∈ f) :
    (graph f).edge a.negate a := by
  change f.Implies a.negate a
  refine ⟨[a], present, by simp, by simp, ?_⟩
  intro l atClause
  exact Or.inr (by simpa using atClause)

private theorem binary_edge (f : CNF V) (a b : Literal V) (present : [a, b] ∈ f) :
    (graph f).edge a.negate b := by
  change f.Implies a.negate b
  refine ⟨[a, b], present, by simp, by simp, ?_⟩
  intro l atClause
  simpa using atClause

theorem graph_to_model (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 2)
    (nonempty : [] ∉ f) (x : V → F₂) (valid : Model (graph f) (literalBit x)) :
    f.eval (decode x) = true := by
  apply (CNF.eval_eq_true_iff _ _).mpr
  intro clause seen
  apply (Clause.eval_eq_true_iff _ _).mpr
  rcases clause with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · exact (nonempty seen).elim
  · refine ⟨a, List.mem_cons_self, ?_⟩
    by_contra inactive
    have start := (literal_truth x a.negate).mpr ((holds_negate (decode x) a).mpr inactive)
    exact inactive ((literal_truth x a).mp (valid.2 _ _ (unit_edge f a seen) start))
  · have noTail : rest = [] := by
      have allowed := width _ seen
      cases rest with
      | nil => rfl
      | cons c tail => simp at allowed
    subst rest
    by_cases first : decode x a.1 = a.2
    · exact ⟨a, List.mem_cons_self, first⟩
    · have start := (literal_truth x a.negate).mpr ((holds_negate (decode x) a).mpr first)
      exact ⟨b, by simp, (literal_truth x b).mp (valid.2 _ _ (binary_edge f a b seen) start)⟩

def positive : (Literal V → F₂) →ₗ[F₂] (V → F₂) where
  toFun x v := x (v, true)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem literal_of_positive (f : CNF V) {y : Literal V → F₂}
    (opposites : OppositeValues (graph f) y) : literalBit (positive y) = y := by
  funext l
  obtain ⟨v, s⟩ := l
  cases s
  · exact (opposites (v, true)).symm
  · rfl

theorem models_image (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 2) (nonempty : [] ∉ f) :
    positive.toAffineMap '' {x | Model (graph f) x} = {x | f.eval (decode x) = true} := by
  ext x
  constructor
  · rintro ⟨y, model, rfl⟩
    apply graph_to_model f width nonempty
    change Model (graph f) (literalBit (positive y))
    rw [literal_of_positive f model.1]
    exact model
  · intro sat
    exact ⟨literalBit x, model_to_graph f x sat, rfl⟩

theorem affine_hull_iff [Fintype V] (f : CNF V)
    (width : ∀ c ∈ f, c.length ≤ 2) (satisfiable : f.Satisfiable) (x : V → F₂) :
    x ∈ affineSpan F₂ {y | f.eval (decode y) = true} ↔
      (∀ a b, Same (graph f) a b → literalBit x a = literalBit x b) ∧
        ∀ a, Path (graph f) a a.negate → literalBit x a = 0 := by
  have nonempty : [] ∉ f := fun present => CNF.not_satisfiable_of_nil_mem present satisfiable
  obtain ⟨σ, sat⟩ := satisfiable
  have base := model_to_graph f (bits σ) (by simpa using sat)
  rw [← models_image f width nonempty, ← AffineSubspace.map_span,
    SignedImplication.affine_hull_exact _ _ base]
  constructor
  · intro member
    obtain ⟨y, inferred, rfl⟩ := AffineSubspace.mem_map.mp member
    change Inferred (graph f) y at inferred
    have identified : literalBit (positive.toAffineMap y) = y := literal_of_positive f inferred.1
    rw [identified]
    exact inferred.2
  · intro rows
    exact AffineSubspace.mem_map.mpr ⟨literalBit x, ⟨literal_opposites f x, rows⟩, rfl⟩

theorem empty_hull_iff_graph (f : CNF V) (width : ∀ c ∈ f, c.length ≤ 2) :
    affineSpan F₂ {y | f.eval (decode y) = true} = ⊥ ↔
      [] ∈ f ∨ ∃ v : V, Same (graph f) (v, true) (v, false) := by
  have graphCondition : ¬ f.Satisfiable ↔
      [] ∈ f ∨ ∃ v : V, Same (graph f) (v, true) (v, false) :=
    CNF.not_satisfiable_iff_of_width_le_two width
  rw [affineSpan_eq_bot, ← graphCondition]
  constructor
  · intro equal
    rintro ⟨a, h⟩
    have occurs : bits a ∈ {y | f.eval (decode y) = true} := by simpa using h
    rw [equal] at occurs
    exact occurs
  · intro no
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x model
    exact no ⟨decode x, model⟩

theorem affine_hull_two_sparse [Fintype V] (f : CNF V)
    (width : ∀ c ∈ f, c.length ≤ 2) (satisfiable : f.Satisfiable) (x : V → F₂) :
    x ∈ affineSpan F₂ {y | f.eval (decode y) = true} ↔
      (∀ a b, Same (graph f) a b → x a.1 + x b.1 = (if a.2 = b.2 then 0 else 1)) ∧
        ∀ a, Path (graph f) a a.negate → x a.1 = (if a.2 then 0 else 1) := by
  rw [affine_hull_iff f width satisfiable]
  simp_rw [equality_row, forced_row]

end TwoCNFAffineHull

#print axioms TwoCNFAffineHull.affine_hull_iff
#print axioms TwoCNFAffineHull.empty_hull_iff_graph
#print axioms TwoCNFAffineHull.affine_hull_two_sparse
