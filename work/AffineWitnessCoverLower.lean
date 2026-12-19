import AffineWitnessRegion
import AffineVolumeSAT
import Mathlib.Data.Fintype.BigOperators

/-! Coordinatewise AND has a witness for every input. The exact minimum
number of affine domains with affine witnesses is nevertheless two to
the number of independent input pairs. -/

namespace AffineWitnessCoverLower

open AffinePivotDefect AffineWitnessRegion AffineUnionProjection AffineVolumeSAT
open scoped BigOperators

abbrev Pair := F₂ × F₂
abbrev Point (n : Nat) := Fin n → Pair
abbrev Output (n : Nat) := Fin n → F₂

def andOutput {n : Nat} (x : Point n) : Output n :=
  fun i => (x i).1 * (x i).2

def gateEquation {n : Nat} (i : Fin n) (side : Bool) : Equation (Point n) (Output n) :=
  { guard := some ((LinearMap.fst F₂ F₂ F₂).comp (LinearMap.proj i), if side then 1 else 0)
    visible := if side then (LinearMap.snd F₂ F₂ F₂).comp (LinearMap.proj i) else 0
    hidden := LinearMap.proj i
    target := 0 }

private theorem sum_zero_iff_equal (a b : F₂) : a + b = 0 ↔ b = a := by
  rcases bit_cases a with ha | ha <;> rcases bit_cases b with hb | hb <;>
    simp only [ha, hb] <;> decide

theorem gate_equations_exact {n : Nat} (x : Point n) (y : Output n) :
    (∀ i side, (gateEquation i side).Holds x y) ↔ y = andOutput x := by
  constructor
  · intro fits
    funext i
    rcases bit_cases (x i).1 with zero | one
    · have fixed := fits i false
      simpa [gateEquation, Equation.Holds, Equation.Active, andOutput, zero] using fixed
    · have fixed := fits i true
      have value : (x i).2 + y i = 0 := by
        simpa [gateEquation, Equation.Holds, Equation.Active, one] using fixed
      simpa [andOutput, one] using (sum_zero_iff_equal _ _).mp value
  · rintro rfl i side
    cases side <;> simp [gateEquation, Equation.Holds, Equation.Active, andOutput,
      sum_zero_iff_equal] <;> intro bit <;> simp [bit]

theorem every_input_extends {n : Nat} (x : Point n) :
    ∃ y, ∀ i side, (gateEquation i side).Holds x y :=
  ⟨andOutput x, (gate_equations_exact x _).mpr rfl⟩

structure Tile (n : Nat) where
  domain : Flat (Point n)
  params : Parameter domain.direction (Output n)
  fits : ∀ d : domain.direction, witness params d = andOutput (domain.center + d.val)

private theorem tile_values {n : Nat} (tile : Tile n) (x : Point n) (member : tile.domain.Has x) :
    witness tile.params ⟨x - tile.domain.center, member⟩ = andOutput x := by
  have check := tile.fits ⟨x - tile.domain.center, member⟩
  simpa only [add_sub_cancel] using check

private theorem pair_card_four : Fintype.card Pair = 4 := by decide

private theorem coordinate_at_most_two {n : Nat} (tile : Tile n) (i : Fin n) :
    (points (tile.domain.map (LinearMap.proj i))).card ≤ 2 := by
  classical
  let projection : Point n →ₗ[F₂] Pair := LinearMap.proj i
  let image := tile.domain.map projection
  let seen := points image
  change seen.card ≤ 2
  by_contra! exceeds
  have dimension : 2 ≤ Module.finrank F₂ image.direction := by
    by_contra! small
    have possibilities : Module.finrank F₂ image.direction = 0 ∨
        Module.finrank F₂ image.direction = 1 := by omega
    have size : seen.card = 2 ^ Module.finrank F₂ image.direction := points_card image
    rcases possibilities with zero | one
    · simp [zero] at size
      omega
    · simp [one] at size
      omega
  have four : 4 ≤ seen.card := by
    rw [show seen.card = 2 ^ Module.finrank F₂ image.direction from points_card image]
    exact Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) dimension
  have full : seen = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
    simpa only [Finset.card_univ, pair_card_four] using four)
  have existsAt (p : Pair) : ∃ x, tile.domain.Has x ∧ x i = p := by
    have present : p ∈ seen := by rw [full]; exact Finset.mem_univ _
    exact (Flat.has_map projection tile.domain p).mp ((mem_points image p).mp present)
  obtain ⟨a, aIn, aPair⟩ := existsAt (0, 0)
  obtain ⟨b, bIn, bPair⟩ := existsAt (0, 1)
  obtain ⟨c, cIn, cPair⟩ := existsAt (1, 0)
  let da : tile.domain.direction := ⟨a - tile.domain.center, aIn⟩
  let db : tile.domain.direction := ⟨b - tile.domain.center, bIn⟩
  let dc : tile.domain.direction := ⟨c - tile.domain.center, cIn⟩
  have ternary :
      witness tile.params (da - db + dc) =
        witness tile.params da - witness tile.params db + witness tile.params dc := by
    simp only [witness, map_add, map_sub]
    abel
  have shift : tile.domain.center + (da - db + dc).val = a - b + c := by
    change tile.domain.center + (a - tile.domain.center - (b - tile.domain.center) +
      (c - tile.domain.center)) = a - b + c
    abel
  rw [tile.fits, shift, show witness tile.params da = andOutput a from tile_values tile a aIn,
    show witness tile.params db = andOutput b from tile_values tile b bIn,
    show witness tile.params dc = andOutput c from tile_values tile c cIn] at ternary
  have bad := congrFun ternary i
  change ((a i - b i + c i).1 * (a i - b i + c i).2) =
    (a i).1 * (a i).2 - (b i).1 * (b i).2 + (c i).1 * (c i).2 at bad
  rw [aPair, bPair, cPair] at bad
  exact (by decide : ((0, 0) - (0, 1) + (1, 0) : Pair).1 *
    ((0, 0) - (0, 1) + (1, 0) : Pair).2 ≠ 0 * 0 - 0 * 1 + 1 * 0) bad

theorem tile_size {n : Nat} (tile : Tile n) : (points tile.domain).card ≤ 2 ^ n := by
  classical
  let observed (i : Fin n) := points (tile.domain.map (LinearMap.proj i))
  have inside : points tile.domain ⊆ Fintype.piFinset observed := by
    intro p member
    exact Fintype.mem_piFinset.mpr fun i =>
      (mem_points _ _).mpr ((Flat.has_map (LinearMap.proj i) tile.domain _).mpr
        ⟨p, (mem_points _ _).mp member, rfl⟩)
  calc
    (points tile.domain).card ≤ (Fintype.piFinset observed).card := Finset.card_le_card inside
    _ = ∏ i, (observed i).card := Fintype.card_piFinset _
    _ ≤ ∏ _i : Fin n, 2 := Finset.prod_le_prod (fun i _ => coordinate_at_most_two tile i)
    _ = 2 ^ n := by simp

def CoversInputs {n : Nat} (tiles : List (Tile n)) : Prop :=
  ∀ x, ∃ tile ∈ tiles, tile.domain.Has x

theorem affine_witness_cover_lower {n : Nat} (tiles : List (Tile n)) (covers : CoversInputs tiles) :
    2 ^ n ≤ tiles.length := by
  classical
  let piece (tile : Tile n) := points tile.domain
  have coversPoints : (Finset.univ : Finset (Point n)) ⊆ tiles.toFinset.biUnion piece := by
    intro p _
    obtain ⟨t, present, fits⟩ := covers p
    exact Finset.mem_biUnion.mpr ⟨t, List.mem_toFinset.mpr present, (mem_points _ _).mpr fits⟩
  have bound : 4 ^ n ≤ tiles.length * 2 ^ n := by
    calc
      4 ^ n = (Finset.univ : Finset (Point n)).card := by simp
      _ ≤ (tiles.toFinset.biUnion piece).card := Finset.card_le_card coversPoints
      _ ≤ ∑ t ∈ tiles.toFinset, (piece t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t ∈ tiles.toFinset, 2 ^ n := Finset.sum_le_sum (fun t _ => tile_size t)
      _ = tiles.toFinset.card * 2 ^ n := by simp
      _ ≤ tiles.length * 2 ^ n := Nat.mul_le_mul_right _ (List.toFinset_card_le tiles)
  rw [show 4 ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; rfl] at bound
  exact Nat.le_of_mul_le_mul_right bound (Nat.two_pow_pos n)

private def firstCoordinates (n : Nat) : Point n →ₗ[F₂] Output n :=
  LinearMap.pi fun i => (LinearMap.fst F₂ F₂ F₂).comp (LinearMap.proj i)

private def phaseDirection (n : Nat) : Submodule F₂ (Point n) :=
  LinearMap.ker (firstCoordinates n)

private def phaseCenter {n : Nat} (bits : Output n) : Point n := fun i => (bits i, 0)

private def phaseSlope {n : Nat} (bits : Output n) : phaseDirection n →ₗ[F₂] Output n where
  toFun d i := bits i * (d.val i).2
  map_add' x y := by
    ext i
    change bits i * ((x.val i).2 + (y.val i).2) = _
    exact mul_add _ _ _
  map_smul' a x := by
    ext i
    change bits i * (a * (x.val i).2) = a * (bits i * (x.val i).2)
    ring

def phaseTile {n : Nat} (bits : Output n) : Tile n where
  domain := ⟨phaseCenter bits, phaseDirection n⟩
  params := (0, phaseSlope bits)
  fits := by
    intro d
    funext i
    have vanishes := congrFun (LinearMap.mem_ker.mp d.property) i
    change (d.val i).1 = 0 at vanishes
    change 0 + bits i * (d.val i).2 = (bits i + (d.val i).1) * (0 + (d.val i).2)
    simp [vanishes]

theorem affine_witness_cover_upper (n : Nat) :
    ∃ tiles : List (Tile n), tiles.length = 2 ^ n ∧ CoversInputs tiles := by
  classical
  let inputChoices : List (Output n) := Finset.univ.toList
  refine ⟨inputChoices.map phaseTile, by simp [inputChoices, ZMod.card], ?_⟩
  intro x
  let bits : Output n := fun i => (x i).1
  refine ⟨phaseTile bits, List.mem_map.mpr ⟨bits, by simp [inputChoices], rfl⟩, ?_⟩
  apply LinearMap.mem_ker.mpr
  funext i
  change (x i).1 - bits i = 0
  exact sub_self _

end AffineWitnessCoverLower

#print axioms AffineWitnessCoverLower.every_input_extends
#print axioms AffineWitnessCoverLower.affine_witness_cover_lower
#print axioms AffineWitnessCoverLower.affine_witness_cover_upper
