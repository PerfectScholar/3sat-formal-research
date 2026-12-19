import AffineChildQueries

/-! Exact fixed-target queries on arbitrary affine scope trees and their
    accounting by dimensions still free at the leaves. -/

namespace AffineQueryTree

open AffineScopeJoin AffinePivotDefect AffineRelationContraction AffineMixedProjection
  AffineOverlapProjection AffineChildQueries Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev ScopeTree (V : Type) [AddCommGroup V] [Module F₂ V] := AffineBoundaryTree.Tree V

noncomputable def mixed {L R : Submodule F₂ V}
    (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) : Submodule F₂ (pull B) :=
  Classical.choose (pure (pull B)).exists_isCompl

theorem mixed_complement {L R : Submodule F₂ V} (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    IsCompl (pure (pull B)) (mixed B) :=
  Classical.choose_spec (pure (pull B)).exists_isCompl

private noncomputable def queries {L R : Submodule F₂ V}
    {B : Submodule F₂ (L ⊔ R : Submodule F₂ V)} (sig : Section B) :
    (Section (mixed B) → Section (childLeft B)) ×
      (Section (mixed B) → Section (childRight B)) :=
  let each := queries_exact B (mixed_complement B) sig
  (Classical.choose each, Classical.choose (Classical.choose_spec each))

private theorem queries_correct {L R : Submodule F₂ V}
    {B : Submodule F₂ (L ⊔ R : Submodule F₂ V)} (sig : Section B)
    (goodL : Section L → Prop) (goodR : Section R → Prop) :
    (∃ h : Section (L ⊔ R), goodL (restrict le_sup_left h) ∧ goodR (restrict le_sup_right h) ∧
      h.comp B.subtype = sig) ↔
    ∃ key, accepted goodL ((queries sig).1 key) ∧ accepted goodR ((queries sig).2 key) :=
  Classical.choose_spec (Classical.choose_spec (queries_exact B (mixed_complement B) sig)) goodL goodR

noncomputable def query : (tree : ScopeTree V) → (B : Submodule F₂ tree.scope) → Section B → Prop
  | .leaf _ good, _, sig => accepted good sig
  | .split left right, B, sig =>
      ∃ key : Section (mixed B),
        query left (childLeft B) ((queries sig).1 key) ∧
        query right (childRight B) ((queries sig).2 key)

theorem query_exact (tree : ScopeTree V) (B : Submodule F₂ tree.scope) (sig : Section B) :
    query tree B sig ↔ accepted tree.good sig := by
  induction tree with
  | leaf => rfl
  | split left right leftExact rightExact =>
      change Submodule F₂ (left.scope ⊔ right.scope : Submodule F₂ V) at B
      change (∃ key : Section (mixed B),
          query left (childLeft B) ((queries sig).1 key) ∧
          query right (childRight B) ((queries sig).2 key)) ↔
        ∃ h : Section (left.scope ⊔ right.scope),
          (left.good (restrict le_sup_left h) ∧ right.good (restrict le_sup_right h)) ∧
          h.comp B.subtype = sig
      calc
        _ ↔ ∃ key : Section (mixed B),
            accepted left.good ((queries sig).1 key) ∧ accepted right.good ((queries sig).2 key) :=
          exists_congr (fun key => and_congr (leftExact _ _) (rightExact _ _))
        _ ↔ _ := (queries_correct sig left.good right.good).symm.trans (by
          simp only [and_assoc])

theorem zero_query_sat (tree : ScopeTree V) :
    query tree ⊥ 0 ↔ ∃ f : Witness V, tree.good (f.comp tree.scope.subtype) := by
  rw [query_exact, ← tree.root_sat]
  rw [tree.table_exact]
  constructor
  · rintro ⟨f, holds, _⟩
    refine ⟨f, holds, ?_⟩
    apply LinearMap.ext
    intro r
    have zero : r = 0 := Subtype.ext ((Submodule.mem_bot (R := F₂)).mp r.property.2)
    rw [zero, map_zero, map_zero]
  · rintro ⟨f, holds, _⟩
    refine ⟨f, holds, ?_⟩
    apply LinearMap.ext
    intro r
    have zero : r = 0 := Subtype.ext ((Submodule.mem_bot (R := F₂)).mp r.property)
    rw [zero, map_zero, map_zero]

def clauseTree : ClauseSet V → ScopeTree V
  | [] => .leaf ⊥ (fun _ => True)
  | clause :: rest => .split (.clauseLeaf clause) (clauseTree rest)

theorem clauseTree_good (formula : ClauseSet V) (f : Witness V) :
    (clauseTree formula).good (f.comp (clauseTree formula).scope.subtype) ↔ Satisfied formula f := by
  induction formula with
  | nil => simp [clauseTree, AffineBoundaryTree.Tree.good, Satisfied]
  | cons clause rest exactRest =>
      let one : ScopeTree V := AffineBoundaryTree.Tree.clauseLeaf clause
      change (one.good (f.comp one.scope.subtype) ∧
        (clauseTree rest).good (f.comp (clauseTree rest).scope.subtype)) ↔ Satisfied (clause :: rest) f
      rw [AffineBoundaryTree.Tree.clauseLeaf_good clause f, exactRest]
      simp [Satisfied]

theorem affine_cnf_exact (formula : ClauseSet V) :
    query (clauseTree formula) ⊥ 0 ↔ ∃ f : Witness V, Satisfied formula f :=
  (zero_query_sat (clauseTree formula)).trans (exists_congr (clauseTree_good formula))

noncomputable def callsShape : (tree : ScopeTree V) → Submodule F₂ tree.scope → CallTree
  | .leaf .., _ => .leaf
  | .split left right, B =>
      .split (finrank F₂ (mixed B)) (callsShape left (childLeft B)) (callsShape right (childRight B))

/-- Charge the mixed dimension at each internal node and the free dimension at
    each leaf. The budget is exactly the free dimension at the query root. -/
noncomputable def usedRank : (tree : ScopeTree V) → Submodule F₂ tree.scope → ℕ
  | .leaf S _, B => finrank F₂ S - finrank F₂ B
  | .split left right, B =>
      usedRank left (childLeft B) + usedRank right (childRight B) + finrank F₂ (mixed B)

theorem usedRank_exact [FiniteDimensional F₂ V] (tree : ScopeTree V) (B : Submodule F₂ tree.scope) :
    usedRank tree B = finrank F₂ tree.scope - finrank F₂ B := by
  induction tree with
  | leaf => rfl
  | split left right leftExact rightExact =>
      change Submodule F₂ (left.scope ⊔ right.scope : Submodule F₂ V) at B
      change usedRank left (childLeft B) + usedRank right (childRight B) + finrank F₂ (mixed B) =
        finrank F₂ (left.scope ⊔ right.scope : Submodule F₂ V) - finrank F₂ B
      rw [leftExact, rightExact]
      exact (free_rank_balance B (mixed_complement B)).symm

theorem pathRank_le_usedRank (tree : ScopeTree V) (B : Submodule F₂ tree.scope) :
    (callsShape tree B).pathRank ≤ usedRank tree B := by
  induction tree with
  | leaf => exact Nat.zero_le _
  | split left right leftBound rightBound =>
      change Submodule F₂ (left.scope ⊔ right.scope : Submodule F₂ V) at B
      have l := leftBound (childLeft B)
      have r := rightBound (childRight B)
      have atMost : max (callsShape left (childLeft B)).pathRank
          (callsShape right (childRight B)).pathRank ≤
          usedRank left (childLeft B) + usedRank right (childRight B) := by omega
      change finrank F₂ (mixed B) + max (callsShape left (childLeft B)).pathRank
        (callsShape right (childRight B)).pathRank ≤
        usedRank left (childLeft B) + usedRank right (childRight B) + finrank F₂ (mixed B)
      omega

theorem call_limit_by_free_rank [FiniteDimensional F₂ V]
    (tree : ScopeTree V) (B : Submodule F₂ tree.scope) :
    (callsShape tree B).calls ≤ (callsShape tree B).nodes *
      2 ^ (finrank F₂ tree.scope - finrank F₂ B) := by
  have bound := pathRank_le_usedRank tree B
  rw [usedRank_exact] at bound
  exact (callsShape tree B).calls_le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) bound))

noncomputable def maxBoundary : (tree : ScopeTree V) → Submodule F₂ tree.scope → ℕ
  | .leaf .., B => finrank F₂ B
  | .split left right, B =>
      max (finrank F₂ B) (max (maxBoundary left (childLeft B)) (maxBoundary right (childRight B)))

theorem boundary_le_path [FiniteDimensional F₂ V] (tree : ScopeTree V) (B : Submodule F₂ tree.scope) :
    maxBoundary tree B ≤ finrank F₂ B + (callsShape tree B).pathRank := by
  induction tree with
  | leaf => exact le_rfl
  | split left right leftBound rightBound =>
      change Submodule F₂ (left.scope ⊔ right.scope : Submodule F₂ V) at B
      have children := child_rank_le_paid B (mixed_complement B)
      have l := leftBound (childLeft B)
      have r := rightBound (childRight B)
      change max (finrank F₂ B) (max (maxBoundary left (childLeft B))
        (maxBoundary right (childRight B))) ≤
        finrank F₂ B + (finrank F₂ (mixed B) + max (callsShape left (childLeft B)).pathRank
          (callsShape right (childRight B)).pathRank)
      omega

end AffineQueryTree

#print axioms AffineQueryTree.query_exact
#print axioms AffineQueryTree.zero_query_sat
#print axioms AffineQueryTree.affine_cnf_exact
#print axioms AffineQueryTree.usedRank_exact
#print axioms AffineQueryTree.pathRank_le_usedRank
#print axioms AffineQueryTree.call_limit_by_free_rank
#print axioms AffineQueryTree.boundary_le_path
