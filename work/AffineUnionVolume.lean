import AffineUnionProjection
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Finset.Powerset

/-! Inclusion-exclusion with equal intersections collected into a common
    signed coefficient. Point sets here specify the semantics of the keys. -/

namespace AffineUnionVolume

open scoped BigOperators

variable {α : Type} [DecidableEq α]

abbrev Coefficients (α : Type) := Finset α →₀ ℤ

def entry (x : α) (piece : Finset α) : ℤ →+ ℤ :=
  if x ∈ piece then AddMonoidHom.id ℤ else 0

theorem entry_apply (x : α) (piece : Finset α) (w : ℤ) :
    entry x piece w = if x ∈ piece then w else 0 := by
  by_cases inside : x ∈ piece <;> simp [entry, inside]

noncomputable def read (x : α) : Coefficients α →+ ℤ :=
  Finsupp.liftAddHom (entry x)

theorem read_single (x : α) (piece : Finset α) (w : ℤ) :
    read x (Finsupp.single piece w) = if x ∈ piece then w else 0 := by
  by_cases inside : x ∈ piece <;> simp [read, entry, inside]

noncomputable def addPiece (piece : Finset α) (state : Coefficients α) : Coefficients α :=
  state + Finsupp.single piece 1 - state.mapDomain (piece ∩ ·)

theorem read_intersections (x : α) (piece : Finset α) (state : Coefficients α) :
    read x (state.mapDomain (piece ∩ ·)) = if x ∈ piece then read x state else 0 := by
  simp only [read, Finsupp.liftAddHom_apply, Finsupp.sum_mapDomain_index_addMonoidHom]
  by_cases inside : x ∈ piece
  · simp only [entry, Finset.mem_inter, inside, true_and, ite_true]
  · simp [entry, inside]

noncomputable def collect (pieces : List (Finset α)) : Coefficients α :=
  pieces.foldr addPiece 0

def members (pieces : List (Finset α)) : Finset α := pieces.foldr (· ∪ ·) ∅

theorem mem_members (pieces : List (Finset α)) (x : α) :
    x ∈ members pieces ↔ ∃ p ∈ pieces, x ∈ p := by
  induction pieces with
  | nil => simp [members]
  | cons p rest ih =>
      change x ∈ p ∪ members rest ↔ _
      rw [Finset.mem_union, ih]
      constructor
      · rintro (one | ⟨r, hr, hit⟩)
        · exact ⟨p, List.mem_cons_self, one⟩
        · exact ⟨r, List.mem_cons_of_mem _ hr, hit⟩
      · rintro ⟨r, hr, hit⟩
        rcases List.mem_cons.mp hr with rfl | more
        · exact Or.inl hit
        · exact Or.inr ⟨r, more, hit⟩

/-- Multiplication by the indicator of the new piece subtracts every point
    that was already counted there. -/
theorem reads_exact (pieces : List (Finset α)) (x : α) :
    read x (collect pieces) = if x ∈ members pieces then 1 else 0 := by
  induction pieces with
  | nil => simp [collect, members]
  | cons p rest prior =>
      change read x (addPiece p (collect rest)) = if x ∈ p ∪ members rest then (1 : ℤ) else 0
      rw [addPiece, map_sub, map_add, read_single, read_intersections, prior]
      by_cases first : x ∈ p <;> by_cases remaining : x ∈ members rest <;>
        simp [Finset.mem_union, first, remaining]

def generated : List (Finset α) → Finset (Finset α)
  | [] => ∅
  | p :: rest => insert p (generated rest ∪ (generated rest).image (p ∩ ·))

theorem support_subset_generated (pieces : List (Finset α)) :
    (collect pieces).support ⊆ generated pieces := by
  induction pieces with
  | nil => simp [collect, generated]
  | cons p rest prior =>
      change (addPiece p (collect rest)).support ⊆
        insert p (generated rest ∪ (generated rest).image (p ∩ ·))
      intro t ht
      rcases Finset.mem_union.mp (Finsupp.support_sub ht) with first | newIntersection
      · rcases Finset.mem_union.mp (Finsupp.support_add first) with old | singleton
        · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (prior old))
        · exact Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp
            (Finsupp.support_single_subset singleton)))
      · obtain ⟨other, old, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support newIntersection)
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨other, prior old, rfl⟩))

def volume (state : Coefficients α) : ℤ := state.sum (fun piece w => w * (piece.card : ℤ))

theorem sum_reads [Fintype α] (state : Coefficients α) :
    (∑ x : α, read x state) = volume state := by
  simp only [read, Finsupp.liftAddHom_apply, Finsupp.sum, volume]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have all : (Finset.univ.filter (· ∈ s)) = s := by ext x; simp
  simp only [entry_apply]
  rw [← Finset.sum_filter, all]
  simp [mul_comm]

theorem volume_exact [Fintype α] (pieces : List (Finset α)) :
    volume (collect pieces) = ((members pieces).card : ℤ) := by
  rw [← sum_reads]
  simp_rw [reads_exact]
  have all : (Finset.univ.filter (· ∈ members pieces)) = members pieces := by ext x; simp
  rw [← Finset.sum_filter, all]
  simp

theorem covers_iff_volume [Fintype α] (pieces : List (Finset α)) (hull : Finset α)
    (included : members pieces ⊆ hull) :
    members pieces = hull ↔ volume (collect pieces) = (hull.card : ℤ) := by
  rw [volume_exact]
  constructor
  · exact fun equality => congrArg (fun s : Finset α => (s.card : ℤ)) equality
  · intro size
    exact Finset.eq_of_subset_of_card_le included (by omega)

end AffineUnionVolume

#print axioms AffineUnionVolume.reads_exact
#print axioms AffineUnionVolume.support_subset_generated
#print axioms AffineUnionVolume.volume_exact
#print axioms AffineUnionVolume.covers_iff_volume
