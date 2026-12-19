import CslibFrontier.Logics.Propositional.CNF
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! The obstruction left by independent XOR equations: even disjoint
    odd-parity equations can select one compatible witness from each
    block. Pairwise incompatibilities use only binary clauses. -/

namespace AffineParityGlues

open Cslib.Logic.PL
open scoped BigOperators

variable {I : Type} {Choice : I → Type}

abbrev Vertex (Choice : I → Type) := Sigma Choice

abbrev Conflicts (compatible : Vertex Choice → Vertex Choice → Prop) (u v : Vertex Choice) : Prop :=
  (u.1 = v.1 ∧ u ≠ v) ∨ (u.1 ≠ v.1 ∧ ¬compatible u v)

def PairwiseCompatible (compatible : Vertex Choice → Vertex Choice → Prop)
    (pick : ∀ i, Choice i) : Prop :=
  ∀ i j, i ≠ j → compatible ⟨i, pick i⟩ ⟨j, pick j⟩

section Finite

variable [Fintype I] [∀ i, Fintype (Choice i)]
variable [DecidableEq I] [∀ i, DecidableEq (Choice i)]

def conflictCNF (vertices : List (Vertex Choice))
    (compatible : Vertex Choice → Vertex Choice → Prop) [DecidableRel compatible] :
    CNF (Vertex Choice) :=
  vertices.flatMap fun u => vertices.filterMap fun v =>
    if Conflicts compatible u v then some [(u, false), (v, false)] else none

def OddOn (indicator : Vertex Choice → Bool) (i : I) : Prop :=
  (∑ a : Choice i, (if indicator ⟨i, a⟩ then (1 : ZMod 2) else 0)) = 1

omit [Fintype I] [∀ i, Fintype (Choice i)] [DecidableEq I] [∀ i, DecidableEq (Choice i)] in
private theorem clause_semantics (indicator : Vertex Choice → Bool) (u v : Vertex Choice) :
    Clause.eval indicator [(u, false), (v, false)] = true ↔
      indicator u = false ∨ indicator v = false := by
  simp [Literal.eval]

omit [Fintype I] [∀ i, Fintype (Choice i)] in
theorem conflicts_exact (vertices : List (Vertex Choice)) (listed : ∀ v, v ∈ vertices)
    (compatible : Vertex Choice → Vertex Choice → Prop) [DecidableRel compatible]
    (indicator : Vertex Choice → Bool) :
    (conflictCNF vertices compatible).eval indicator = true ↔
      ∀ u v, Conflicts compatible u v → indicator u = false ∨ indicator v = false := by
  rw [conflictCNF, CNF.eval_flatMap_eq_true_iff]
  constructor
  · intro h u v bad
    have clauses := (CNF.eval_eq_true_iff _ _).mp (h u (listed u))
    apply (clause_semantics _ _ _).mp
    exact clauses _ (List.mem_filterMap.mpr ⟨v, listed v, by simp [bad]⟩)
  · intro h u _
    apply (CNF.eval_eq_true_iff _ _).mpr
    intro c hc
    obtain ⟨v, _, eq⟩ := List.mem_filterMap.mp hc
    by_cases bad : Conflicts compatible u v
    · simp only [ite_eq_left bad, Option.some.injEq] at eq
      subst c
      exact (clause_semantics _ _ _).mpr (h u v bad)
    · simp [bad] at eq

omit [Fintype I] [∀ i, Fintype (Choice i)] in
theorem conflict_width (vertices : List (Vertex Choice))
    (compatible : Vertex Choice → Vertex Choice → Prop) [DecidableRel compatible] :
    ∀ clause ∈ conflictCNF vertices compatible, clause.length = 2 := by
  intro c hc
  obtain ⟨u, _, hc⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, _, eq⟩ := List.mem_filterMap.mp hc
  by_cases bad : Conflicts compatible u v
  · simp only [ite_eq_left bad, Option.some.injEq] at eq
    subst c
    rfl
  · simp [bad] at eq

omit [Fintype I] [∀ i, Fintype (Choice i)] in
theorem conflict_count_bound (vertices : List (Vertex Choice))
    (compatible : Vertex Choice → Vertex Choice → Prop) [DecidableRel compatible] :
    (conflictCNF vertices compatible).length ≤ vertices.length ^ 2 := by
  let clauses (u : Vertex Choice) := vertices.filterMap fun v =>
    if Conflicts compatible u v then some [(u, false), (v, false)] else none
  have bound (xs : List (Vertex Choice)) : (xs.flatMap clauses).length ≤ xs.length * vertices.length := by
    induction xs with
    | nil => simp
    | cons u xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have shorter : (clauses u).length ≤ vertices.length := List.length_filterMap_le _ _
      omega
  rw [Nat.pow_two]
  exact bound vertices

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (Choice i)] in
private theorem odd_has_choice (indicator : Vertex Choice → Bool) (i : I) (odd : OddOn indicator i) :
    ∃ a : Choice i, indicator ⟨i, a⟩ = true := by
  by_contra none
  have zero (a : Choice i) : indicator ⟨i, a⟩ = false := by
    cases h : indicator ⟨i, a⟩
    · rfl
    · exact False.elim (none ⟨a, h⟩)
  simp [OddOn, zero] at odd

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (Choice i)] in
private theorem selected_odd (indicator : Vertex Choice → Bool) (i : I) (chosen : Choice i)
    (ok : indicator ⟨i, chosen⟩ = true)
    (other : ∀ a : Choice i, a ≠ chosen → indicator ⟨i, a⟩ = false) : OddOn indicator i := by
  unfold OddOn
  rw [Finset.sum_eq_single chosen]
  · simp [ok]
  · intro a _ ne
    simp [other a ne]
  · simp

omit [Fintype I] in
/-- Disjoint odd parity groups and a binary CNF are exactly sufficient to
    encode a mutually compatible choice in every group. -/
theorem parity_selects_compatible
    (vertices : List (Vertex Choice)) (listed : ∀ v, v ∈ vertices)
    (compatible : Vertex Choice → Vertex Choice → Prop) [DecidableRel compatible] :
    (∃ indicator, (conflictCNF vertices compatible).eval indicator = true ∧ ∀ i, OddOn indicator i) ↔
      ∃ pick, PairwiseCompatible compatible pick := by
  classical
  constructor
  · rintro ⟨indicator, sat, odd⟩
    have enough (i : I) := odd_has_choice indicator i (odd i)
    let pick (i : I) : Choice i := Classical.choose (enough i)
    have selected (i : I) : indicator ⟨i, pick i⟩ = true := Classical.choose_spec (enough i)
    refine ⟨pick, fun i j different => ?_⟩
    by_contra fails
    have conflict : Conflicts compatible ⟨i, pick i⟩ ⟨j, pick j⟩ := Or.inr ⟨different, fails⟩
    have edge := (conflicts_exact vertices listed compatible indicator).mp sat _ _ conflict
    simp [selected] at edge
  · rintro ⟨pick, hPick⟩
    let indicator (v : Vertex Choice) := decide (v = ⟨v.1, pick v.1⟩)
    have active (i : I) : indicator ⟨i, pick i⟩ = true := by simp [indicator]
    have inactive (i : I) (a : Choice i) (hne : a ≠ pick i) : indicator ⟨i, a⟩ = false := by
      simp [indicator, hne]
    refine ⟨indicator, (conflicts_exact vertices listed compatible indicator).mpr ?_, ?_⟩
    · intro u v bad
      cases hu : indicator u with
      | false => exact Or.inl rfl
      | true =>
        right
        cases hv : indicator v with
        | false => rfl
        | true =>
          have uChosen : u = ⟨u.1, pick u.1⟩ := of_decide_eq_true hu
          have vChosen : v = ⟨v.1, pick v.1⟩ := of_decide_eq_true hv
          rcases bad with ⟨same, distinct⟩ | ⟨different, incompatible⟩
          · exact False.elim (distinct (uChosen.trans ((congrArg (fun i => (⟨i, pick i⟩ : Vertex Choice)) same).trans vChosen.symm)))
          · exact False.elim (incompatible (uChosen.symm ▸ vChosen.symm ▸ hPick u.1 v.1 different))
    · intro i
      exact selected_odd indicator i (pick i) (active i) (inactive i)

end Finite

section Gluing

variable {V : Type} [DecidableEq V]

def Scope (blocks : I → CNF V) (i : I) : Finset V := (blocks i).vars.toFinset

def completeLocal {s : Finset V} (assignment : s → Bool) (v : V) : Bool :=
  if h : v ∈ s then assignment ⟨v, h⟩ else false

abbrev LocalModels (blocks : I → CNF V) (i : I) :=
  {a : Scope blocks i → Bool // (blocks i).eval (completeLocal a) = true}

def Agree (blocks : I → CNF V) (u v : Vertex (LocalModels blocks)) : Prop :=
  ∀ (x : V) (hu : x ∈ Scope blocks u.1) (hv : x ∈ Scope blocks v.1),
    u.2.val ⟨x, hu⟩ = v.2.val ⟨x, hv⟩

/-- Local satisfying assignments that agree pairwise on shared variables
    glue to one satisfying assignment of the original formula. -/
theorem block_models_glue (blocks : I → CNF V) :
    (∃ a : V → Bool, ∀ i, (blocks i).eval a = true) ↔
      ∃ pick, PairwiseCompatible (Agree blocks) pick := by
  classical
  constructor
  · rintro ⟨a, sat⟩
    let pick (i : I) : LocalModels blocks i := ⟨fun v => a v.val, by
      have agrees : (blocks i).eval (completeLocal (fun v : Scope blocks i => a v.val)) =
          (blocks i).eval a := CNF.eval_congr (fun v hv => by
            have inside : v ∈ Scope blocks i := List.mem_toFinset.mpr hv
            simp [completeLocal, inside])
      rw [agrees, sat i]⟩
    exact ⟨pick, fun i j _ v _ _ => rfl⟩
  · rintro ⟨pick, across⟩
    let a (v : V) : Bool :=
      if h : ∃ i, v ∈ Scope blocks i then
        (pick (Classical.choose h)).val ⟨v, Classical.choose_spec h⟩
      else false
    have preserves (i : I) (v : V) (hv : v ∈ Scope blocks i) :
        a v = (pick i).val ⟨v, hv⟩ := by
      have appears : ∃ j, v ∈ Scope blocks j := ⟨i, hv⟩
      let j := Classical.choose appears
      change (if h : ∃ j, v ∈ Scope blocks j then
          (pick (Classical.choose h)).val ⟨v, Classical.choose_spec h⟩ else false) =
        (pick i).val ⟨v, hv⟩
      rw [dite_eq_left appears]
      by_cases eq : j = i
      · change (pick j).val ⟨v, Classical.choose_spec appears⟩ = _
        subst i
        rfl
      · exact across j i eq v (Classical.choose_spec appears) hv
    refine ⟨a, fun i => ?_⟩
    have agrees : (blocks i).eval a = (blocks i).eval (completeLocal (pick i).val) :=
      CNF.eval_congr (fun v vmem => by
        have inside : v ∈ Scope blocks i := List.mem_toFinset.mpr vmem
        simpa [completeLocal, inside] using preserves i v inside)
    exact agrees.trans (pick i).property

theorem grouped_reduction (blocks : I → CNF V) [Fintype I] [DecidableEq I]
    [∀ i, Fintype (LocalModels blocks i)] [∀ i, DecidableEq (LocalModels blocks i)]
    [DecidableRel (Agree blocks)] (vertices : List (Vertex (LocalModels blocks)))
    (listed : ∀ v, v ∈ vertices) :
    (∃ a : V → Bool, ∀ i, (blocks i).eval a = true) ↔
      ∃ indicator, (conflictCNF vertices (Agree blocks)).eval indicator = true ∧ ∀ i, OddOn indicator i :=
  (block_models_glue blocks).trans (parity_selects_compatible vertices listed (Agree blocks)).symm

theorem scope_bound (blocks : I → CNF V) (i : I) (w : Nat)
    (width : ∀ c ∈ blocks i, c.length ≤ w) : (Scope blocks i).card ≤ w * (blocks i).length := by
  have length (f : CNF V) (h : ∀ c ∈ f, c.length ≤ w) :
      (f.map List.length).sum ≤ w * f.length := by
    induction f with
    | nil => simp
    | cons c f ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
      have first := h c (by simp)
      have rest := ih (fun d hd => h d (List.mem_cons_of_mem c hd))
      omega
  exact ((List.toFinset_card_le _).trans (by
    rw [CNF.length_vars]
    exact length (blocks i) width))

theorem local_choices_bound (blocks : I → CNF V) (i : I) (w : Nat)
    [Fintype (LocalModels blocks i)] (width : ∀ c ∈ blocks i, c.length ≤ w) :
    Fintype.card (LocalModels blocks i) ≤ 2 ^ (w * (blocks i).length) := by
  have choices := Fintype.card_le_of_injective
    (fun (choice : LocalModels blocks i) => choice.val) Subtype.val_injective
  have all : Fintype.card (Scope blocks i → Bool) = 2 ^ (Scope blocks i).card := by
    simp
  rw [all] at choices
  exact choices.trans (Nat.pow_le_pow_right (by decide) (scope_bound blocks i w width))

end Gluing

end AffineParityGlues

#print axioms AffineParityGlues.conflicts_exact
#print axioms AffineParityGlues.parity_selects_compatible
#print axioms AffineParityGlues.block_models_glue
#print axioms AffineParityGlues.grouped_reduction
#print axioms AffineParityGlues.local_choices_bound
