import AffineScopeJoin
import Mathlib.Data.Fintype.BigOperators

/-! Recursively composing exact affine boundary tables. -/

namespace AffineBoundaryTree

open AffineScopeJoin AffinePivotDefect Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

inductive Tree (V : Type) [AddCommGroup V] [Module F₂ V] where
  | leaf (S : Submodule F₂ V) (good : Section S → Prop)
  | split (left right : Tree V)

def Tree.scope : Tree V → Submodule F₂ V
  | .leaf S _ => S
  | .split left right => left.scope ⊔ right.scope

def Tree.good : (tree : Tree V) → Section tree.scope → Prop
  | .leaf _ good => good
  | .split left right => fun f =>
      left.good (restrict le_sup_left f) ∧ right.good (restrict le_sup_right f)

private def clauseScope (clause : Clause V) : Submodule F₂ V :=
  Submodule.span F₂ {row | ∃ lit ∈ clause, lit.1 = row}

def Tree.clauseLeaf (clause : Clause V) : Tree V :=
  .leaf (clauseScope clause) fun f =>
    ∃ lit, ∃ inside : lit ∈ clause,
      f ⟨lit.1, Submodule.subset_span ⟨lit, inside, rfl⟩⟩ = lit.2

theorem Tree.clauseLeaf_good (clause : Clause V) (f : V →ₗ[F₂] F₂) :
    (Tree.clauseLeaf clause).good (f.comp (Tree.clauseLeaf clause).scope.subtype) ↔
      Satisfied [clause] f := by
  change (∃ lit, ∃ _ : lit ∈ clause, f lit.1 = lit.2) ↔ Satisfied [clause] f
  simp [Satisfied, exists_prop]

def Tree.table : (tree : Tree V) → (out : Submodule F₂ V) →
    Section (Boundary tree.scope out) → Prop
  | .leaf _ good, _, sig => Trace inf_le_left good sig
  | .split left right, out, sig =>
      ∃ joint : Section (JoinScope left.scope right.scope out),
        restrict (boundary_le_join left.scope right.scope out) joint = sig ∧
        left.table (right.scope ⊔ out) (restrict le_sup_left joint) ∧
        right.table (left.scope ⊔ out) (restrict le_sup_right joint)

theorem Tree.table_exact (tree : Tree V) (out : Submodule F₂ V)
    (sig : Section (Boundary tree.scope out)) :
    tree.table out sig ↔ Trace inf_le_left tree.good sig := by
  induction tree generalizing out with
  | leaf => rfl
  | split left right leftExact rightExact =>
      change Section (Boundary (left.scope ⊔ right.scope) out) at sig
      change (∃ joint : Section (JoinScope left.scope right.scope out),
          restrict (boundary_le_join left.scope right.scope out) joint = sig ∧
          left.table (right.scope ⊔ out) (restrict le_sup_left joint) ∧
          right.table (left.scope ⊔ out) (restrict le_sup_right joint)) ↔
        Trace inf_le_left
          (fun f => left.good (restrict le_sup_left f) ∧ right.good (restrict le_sup_right f)) sig
      rw [join_exact left.scope right.scope out]
      simp only [leftExact, rightExact]

theorem Tree.root_sat (tree : Tree V) :
    tree.table ⊥ 0 ↔ ∃ f : V →ₗ[F₂] F₂, tree.good (f.comp tree.scope.subtype) := by
  rw [Tree.table_exact]
  constructor
  · rintro ⟨f, ok, _⟩
    obtain ⟨Q, complement⟩ := tree.scope.exists_isCompl
    let full := f.comp (tree.scope.projectionOnto Q complement)
    have same : full.comp tree.scope.subtype = f := by
      ext x
      exact congrArg f (tree.scope.projectionOnto_apply_left complement x)
    exact ⟨full, same.symm ▸ ok⟩
  · rintro ⟨f, ok⟩
    refine ⟨_, ok, ?_⟩
    ext x
    have zero : (x : V) = 0 := (Submodule.mem_bot (R := F₂)).mp x.property.2
    rw [show x = 0 from Subtype.ext zero, map_zero, map_zero]

theorem signature_count [FiniteDimensional F₂ V] (S : Submodule F₂ V) :
    Nat.card (Section S) = 2 ^ finrank F₂ S := by
  classical
  let basis := Module.finBasis F₂ S
  rw [Nat.card_congr (basis.constr F₂).toEquiv.symm, Nat.card_eq_fintype_card,
    Fintype.card_fun, Fintype.card_fin, ZMod.card]

/-! Count only assignments considered by the direct table procedure. -/

noncomputable def Tree.candidates (tree : Tree V) (out : Submodule F₂ V) : ℕ :=
  match tree with
  | .leaf S _ => 2 ^ finrank F₂ S
  | .split left right => 2 ^ finrank F₂ (JoinScope left.scope right.scope out) +
      left.candidates (right.scope ⊔ out) + right.candidates (left.scope ⊔ out)

def Tree.leaves : Tree V → ℕ
  | .leaf .. => 1
  | .split left right => left.leaves + right.leaves

def Tree.merges : Tree V → ℕ
  | .leaf .. => 0
  | .split left right => 1 + left.merges + right.merges

def Tree.bounded (leafRank width : ℕ) (tree : Tree V) (out : Submodule F₂ V) : Prop :=
  match tree with
  | .leaf S _ => finrank F₂ S ≤ leafRank ∧ finrank F₂ (Boundary S out) ≤ width
  | .split left right => finrank F₂ (Boundary (left.scope ⊔ right.scope) out) ≤ width ∧
      left.bounded leafRank width (right.scope ⊔ out) ∧
      right.bounded leafRank width (left.scope ⊔ out)

theorem Tree.bounded_boundary {leafRank width : ℕ} {tree : Tree V} {out : Submodule F₂ V}
    (bounded : tree.bounded leafRank width out) :
    finrank F₂ (Boundary tree.scope out) ≤ width := by
  cases tree with
  | leaf => exact bounded.2
  | split => exact bounded.1

theorem Tree.candidates_le [FiniteDimensional F₂ V] {leafRank width : ℕ}
    {tree : Tree V} {out : Submodule F₂ V} (bounded : tree.bounded leafRank width out) :
    tree.candidates out ≤ tree.leaves * 2 ^ leafRank + tree.merges * 2 ^ (2 * width) := by
  induction tree generalizing out with
  | leaf S good =>
      simpa [Tree.candidates, Tree.leaves, Tree.merges] using
        (Nat.pow_le_pow_right (by decide : 0 < 2) bounded.1)
  | split left right leftBound rightBound =>
      obtain ⟨_, lb, rb⟩ := bounded
      have lRank := Tree.bounded_boundary lb
      have rRank := Tree.bounded_boundary rb
      change finrank F₂ (LeftBoundary left.scope right.scope out) ≤ width at lRank
      change finrank F₂ (RightBoundary left.scope right.scope out) ≤ width at rRank
      have balance := join_rank left.scope right.scope out
      have rankBound : finrank F₂ (JoinScope left.scope right.scope out) ≤ 2 * width := by omega
      have merge := Nat.pow_le_pow_right (by decide : 0 < 2) rankBound
      have lWork := leftBound lb
      have rWork := rightBound rb
      simp only [Tree.candidates, Tree.leaves, Tree.merges, Nat.add_mul, Nat.one_mul]
      omega

/-- Testing extendibility against every possible external boundary predicate
    determines the table exactly. -/
theorem trace_indistinguishable_iff {S : Type} (a b : S → Prop) :
    (∀ outside : S → Prop, (∃ s, a s ∧ outside s) ↔ (∃ s, b s ∧ outside s)) ↔
      (∀ s, a s ↔ b s) := by
  constructor
  · intro same s
    simpa using same (fun t => t = s)
  · intro same outside
    simp only [same]

/-- Every different individual signature can be separated by a single row test. -/
theorem distinct_signatures_have_unit {S : Submodule F₂ V} {f g : Section S}
    (different : f ≠ g) : ∃ row : S, f row ≠ g row := by
  by_contra! equal
  exact different (LinearMap.ext equal)

theorem signature_label_minimum [FiniteDimensional F₂ V] (S : Submodule F₂ V)
    {Label : Type} [Finite Label] (label : Section S → Label)
    (preserves : ∀ f g, label f = label g → ∀ row, f row = g row) :
    2 ^ finrank F₂ S ≤ Nat.card Label := by
  rw [← signature_count]
  exact Nat.card_le_card_of_injective label (fun _ _ same => LinearMap.ext (preserves _ _ same))

/-- Two independent reading equations and their XOR cannot have the values
    zero, zero, one. Pairwise intersections of the three lines alone omit this check. -/
theorem xor_conflict (f : V →ₗ[F₂] F₂) (l r : V)
    (left : f l = 0) (right : f r = 0) : f (l + r) ≠ 1 := by
  rw [map_add, left, right, zero_add]
  decide

end AffineBoundaryTree

#print axioms AffineBoundaryTree.Tree.table_exact
#print axioms AffineBoundaryTree.Tree.root_sat
#print axioms AffineBoundaryTree.Tree.clauseLeaf_good
#print axioms AffineBoundaryTree.signature_count
#print axioms AffineBoundaryTree.Tree.candidates_le
#print axioms AffineBoundaryTree.trace_indistinguishable_iff
#print axioms AffineBoundaryTree.signature_label_minimum
