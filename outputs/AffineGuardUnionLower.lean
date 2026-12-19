import AffineVolumeSAT
import Mathlib.Data.Fintype.BigOperators

/-! Separate selector groups can stay factored even when a single explicit
union of affine branches would be large. The example has one two-equation
guarded factor per independent selector. -/

namespace AffineGuardUnionLower

open AffinePivotDefect AffineUnionProjection AffineVolumeSAT
open scoped BigOperators

abbrev Pair := F₂ × F₂
abbrev Point (n : Nat) := Fin n → Pair
abbrev Selectors (n : Nat) := Fin n → F₂

def BranchAccepts {n : Nat} (x : Point n) (choice : Selectors n) : Prop :=
  ∀ i, (if choice i = 0 then (x i).1 else (x i).2) = 0

def Survives {n : Nat} (x : Point n) : Prop := ∃ choice, BranchAccepts x choice

theorem survives_iff {n : Nat} (x : Point n) : Survives x ↔ ∀ i, x i ≠ (1, 1) := by
  constructor
  · rintro ⟨choice, good⟩ i zero
    have contradicts := good i
    rcases bit_cases (choice i) with bit | bit <;> simp [bit, zero] at contradicts
  · intro good
    refine ⟨fun i => if (x i).1 = 0 then 0 else 1, fun i => ?_⟩
    by_cases first : (x i).1 = 0
    · simp [first]
    · have one := (bit_cases (x i).1).resolve_left first
      have second : (x i).2 = 0 := (bit_cases (x i).2).resolve_right (fun two =>
        good i (Prod.ext one two))
      simp [first, second]

private def triangle : Finset Pair := Finset.univ.erase (1, 1)

private theorem triangle_size : triangle.card = 3 := by decide

private theorem coordinate_limit {n : Nat} (piece : Flat (Point n))
    (valid : ∀ x, piece.Has x → Survives x) (i : Fin n) :
    ((points piece).image (fun x => x i)).card ≤ 2 := by
  classical
  let seen := (points piece).image (fun x => x i)
  have inside : seen ⊆ triangle := by
    intro value present
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp present
    exact Finset.mem_erase.mpr ⟨(survives_iff x).mp (valid x ((mem_points _ _).mp hx)) i,
      Finset.mem_univ _⟩
  change seen.card ≤ 2
  by_contra! large
  have full := Finset.eq_of_subset_of_card_le inside (by rw [triangle_size]; omega)
  have zero : (0, 0) ∈ seen := by rw [full]; decide
  have left : (1, 0) ∈ seen := by rw [full]; decide
  have right : (0, 1) ∈ seen := by rw [full]; decide
  obtain ⟨a, existsA, imageA⟩ := Finset.mem_image.mp zero
  obtain ⟨b, existsB, imageB⟩ := Finset.mem_image.mp left
  obtain ⟨c, existsC, imageC⟩ := Finset.mem_image.mp right
  have point := piece.ternary ((mem_points _ _).mp existsA) ((mem_points _ _).mp existsB)
    ((mem_points _ _).mp existsC)
  apply (survives_iff (a - b + c)).mp (valid _ point) i
  change a i - b i + c i = (1, 1)
  rw [imageA, imageB, imageC]
  decide

private theorem one_flat_limit {n : Nat} (piece : Flat (Point n))
    (valid : ∀ x, piece.Has x → Survives x) :
    (points piece).card ≤ 2 ^ n := by
  classical
  let observed (i : Fin n) := (points piece).image (fun x => x i)
  have included : points piece ⊆ Fintype.piFinset observed := by
    intro point member
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_image.mpr ⟨point, member, rfl⟩
  calc
    (points piece).card ≤ (Fintype.piFinset observed).card := Finset.card_le_card included
    _ = ∏ i, (observed i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin n, 2 := Finset.prod_le_prod (fun i _ => coordinate_limit piece valid i)
    _ = 2 ^ n := by simp

/-- Even arbitrary affine flats cannot keep an explicit union small for this
    conjunction of independent selector groups, after forgetting the selectors. -/
theorem explicit_union_lower {n : Nat} (pieces : List (Flat (Point n)))
    (exactProjection : ∀ x, Covers pieces x ↔ Survives x) :
    3 ^ n ≤ pieces.length * 2 ^ n := by
  classical
  let target := Fintype.piFinset (fun _ : Fin n => triangle)
  have count : target.card = 3 ^ n := by simp [target, Fintype.card_piFinset, triangle_size]
  have included : target ⊆ pieces.toFinset.biUnion points := by
    intro x present
    have valid : Survives x := (survives_iff x).mpr fun i =>
      (Finset.mem_erase.mp (Fintype.mem_piFinset.mp present i)).1
    obtain ⟨piece, used, fits⟩ := (exactProjection x).mpr valid
    exact Finset.mem_biUnion.mpr ⟨piece, List.mem_toFinset.mpr used, (mem_points _ _).mpr fits⟩
  have bounded (piece : Flat (Point n)) (used : piece ∈ pieces.toFinset) : (points piece).card ≤ 2 ^ n :=
    one_flat_limit piece (fun x fits => (exactProjection x).mp ⟨piece, List.mem_toFinset.mp used, fits⟩)
  calc
    3 ^ n = target.card := count.symm
    _ ≤ (pieces.toFinset.biUnion points).card := Finset.card_le_card included
    _ ≤ ∑ p ∈ pieces.toFinset, (points p).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ pieces.toFinset, 2 ^ n := Finset.sum_le_sum bounded
    _ = pieces.toFinset.card * 2 ^ n := by simp
    _ ≤ pieces.length * 2 ^ n := Nat.mul_le_mul_right _ (List.toFinset_card_le pieces)

end AffineGuardUnionLower

#print axioms AffineGuardUnionLower.survives_iff
#print axioms AffineGuardUnionLower.explicit_union_lower
