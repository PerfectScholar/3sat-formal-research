import AffineStream
import AffineRelationContraction

/-! The remaining equations of a projected piece live on the intersection
    of its normal space and the suffix row space. -/

namespace AffineStreamFrontier

open AffinePivotDefect AffineUnionProjection AffineScopeJoin
  AffineRelationContraction Module
open scoped BigOperators

variable {V : Type} [AddCommGroup V] [Module F₂ V]

def fixedSlice (normal : Submodule F₂ V) (base : Witness V) : Flat (Witness V) :=
  ⟨base, normal.dualAnnihilator⟩

theorem fixedSlice_has (normal : Submodule F₂ V) (base f : Witness V) :
    (fixedSlice normal base).Has f ↔ f.comp normal.subtype = base.comp normal.subtype := by
  change f - base ∈ normal.dualAnnihilator ↔ _
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro fixed
    apply LinearMap.ext
    intro row
    exact sub_eq_zero.mp (fixed row.val row.property)
  · intro eq row inside
    exact sub_eq_zero.mpr (LinearMap.congr_fun eq ⟨row, inside⟩)

theorem projected_normal (normal remaining : Submodule F₂ V)
    (base : Witness V) (target : Section remaining) :
    ((fixedSlice normal base).map remaining.subtype.dualMap).Has target ↔
      restrict (A := normal ⊓ remaining) inf_le_left (base.comp normal.subtype) =
        restrict inf_le_right target := by
  have exact := profile_exact normal remaining
    (fun f => f = base.comp normal.subtype) target
  rw [Flat.has_map]
  simp only [fixedSlice_has]
  change (∃ f : Witness V, f.comp normal.subtype = base.comp normal.subtype ∧
    f.comp remaining.subtype = target) ↔ _
  rw [← exact]
  unfold profile Trace
  exact exists_eq_left

/-- A past normal subspace leaves only shared directions in the suffix. -/
theorem projected_normal_bound [FiniteDimensional F₂ V] {normal past remaining : Submodule F₂ V}
    (alreadyUsed : normal ≤ past) :
    finrank F₂ (normal ⊓ remaining : Submodule F₂ V) ≤
      finrank F₂ (past ⊓ remaining : Submodule F₂ V) :=
  Submodule.finrank_mono (inf_le_inf_right remaining alreadyUsed)

def joinedFibre (J R : Submodule F₂ V) (y : Section R) :=
  { f : Section (J ⊔ R) // restrict le_sup_right f = y }

def boundaryFibre (J R : Submodule F₂ V) (y : Section R) :=
  { f : Section J // restrict (A := J ⊓ R) inf_le_left f = restrict inf_le_right y }

def boundaryRead (J R : Submodule F₂ V) (y : Section R) :
    joinedFibre J R y → boundaryFibre J R y := fun f =>
  ⟨restrict le_sup_left f.val, by
    calc
      _ = restrict inf_le_right (restrict le_sup_right f.val) := by
        rw [restrict_chain, restrict_chain]
      _ = _ := congrArg (restrict (A := J ⊓ R) inf_le_right) f.property⟩

/-- The dense alternative to signed-piece projection. Each consistent
    boundary assignment on the left has exactly one extension with the
    fixed suffix assignment on the right. -/
theorem boundaryRead_bijective (J R : Submodule F₂ V) (y : Section R) :
    Function.Bijective (boundaryRead J R y) := by
  constructor
  · intro f g same
    apply Subtype.ext
    apply sections_equal_on_sup
    · exact congrArg (fun f : boundaryFibre J R y => f.val) same
    · exact f.property.trans g.property.symm
  · intro f
    obtain ⟨both, left, right⟩ := glue f.val y f.property
    exact ⟨⟨both, right⟩, Subtype.ext left⟩

theorem boundary_sum (J R : Submodule F₂ V) (y : Section R)
    [Fintype (joinedFibre J R y)] [Fintype (boundaryFibre J R y)] (score : Section J → ℤ) :
    (∑ f : joinedFibre J R y, score (restrict le_sup_left f.val)) =
      ∑ g : boundaryFibre J R y, score g.val :=
  Fintype.sum_equiv (Equiv.ofBijective _ (boundaryRead_bijective J R y)) _ _ (fun _ => rfl)

/-- The sequential interface after the clause can be computed from the
    previous interface and the present clause scope alone. -/
theorem next_interface (past live clause next : Submodule F₂ V)
    (clauseIn : clause ≤ live) (nextIn : next ≤ live) :
    (past ⊔ clause) ⊓ next = ((past ⊓ live) ⊔ clause) ⊓ next := by
  apply le_antisymm
  · intro x inside
    obtain ⟨p, hp, c, hc, eq⟩ := Submodule.mem_sup.mp inside.1
    have inLive : p ∈ live := by
      rw [show p = x - c by rw [← eq, add_sub_cancel_right]]
      exact live.sub_mem (nextIn inside.2) (clauseIn hc)
    exact ⟨Submodule.mem_sup.mpr ⟨p, ⟨hp, inLive⟩, c, hc, eq⟩, inside.2⟩
  · exact inf_le_inf_right next (sup_le_sup_right inf_le_left clause)

theorem one_clause_rank [FiniteDimensional F₂ V] (past live clause : Submodule F₂ V) :
    finrank F₂ ((past ⊓ live) ⊔ clause : Submodule F₂ V) ≤
      finrank F₂ (past ⊓ live : Submodule F₂ V) + finrank F₂ clause := by
  have balance := Submodule.finrank_sup_add_finrank_inf_eq (past ⊓ live) clause
  omega

theorem dense_cases_bound [FiniteDimensional F₂ V] (past live clause : Submodule F₂ V) (k : ℕ)
    (frontier : finrank F₂ (past ⊓ live : Submodule F₂ V) ≤ k)
    (clauseRank : finrank F₂ clause ≤ 3) :
    Nat.card (Section ((past ⊓ live) ⊔ clause : Submodule F₂ V)) ≤ 2 ^ (k + 3) := by
  rw [AffineBoundaryTree.signature_count]
  exact Nat.pow_le_pow_right (by decide)
    ((one_clause_rank past live clause).trans (Nat.add_le_add frontier clauseRank))

end AffineStreamFrontier

#print axioms AffineStreamFrontier.projected_normal
#print axioms AffineStreamFrontier.projected_normal_bound
#print axioms AffineStreamFrontier.boundaryRead_bijective
#print axioms AffineStreamFrontier.boundary_sum
#print axioms AffineStreamFrontier.next_interface
#print axioms AffineStreamFrontier.one_clause_rank
#print axioms AffineStreamFrontier.dense_cases_bound
