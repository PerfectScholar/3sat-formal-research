import AffineUnionProjection
import AffineDecisionElimination
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A union of two affine branches can be described by tests of two affine
syndromes. For independent syndromes, every exact affine-clause description
requires at least the sum of the ranks minus one clauses. -/

namespace AffinePairedCover

open AffinePivotDefect AffineUnionProjection AffineDecisionElimination Module
open scoped BigOperators

variable {L R : Type} [AddCommGroup L] [Module F₂ L] [AddCommGroup R] [Module F₂ R]

abbrev Detector (L R : Type) [AddCommGroup L] [Module F₂ L] [AddCommGroup R] [Module F₂ R] :=
  Dual F₂ L × Dual F₂ R

def Hits (d : Detector L R) (x : L) (y : R) : Prop := d.1 x = 1 ∧ d.2 y = 1

def Detects {ι : Type} (checks : ι → Detector L R) : Prop :=
  ∀ x : L, ∀ y : R, x ≠ 0 → y ≠ 0 → ∃ i, Hits (checks i) x y

private theorem nonzero_annihilator {V I : Type} [AddCommGroup V] [Module F₂ V]
    [FiniteDimensional F₂ V] [Fintype I] (forms : I → Dual F₂ V)
    (small : Fintype.card I < finrank F₂ V) :
    ∃ x : V, x ≠ 0 ∧ ∀ i, forms i x = 0 := by
  let observation : V →ₗ[F₂] (I → F₂) := LinearMap.pi forms
  by_contra absent
  have injective : Function.Injective observation := by
    intro x y same
    apply sub_eq_zero.mp
    by_contra different
    apply absent
    refine ⟨x - y, different, fun i => ?_⟩
    have point := congrFun same i
    change forms i x = forms i y at point
    rw [map_sub, point, sub_self]
  have rangeBound := Submodule.finrank_le (LinearMap.range observation)
  rw [LinearMap.finrank_range_of_inj injective, Module.finrank_pi] at rangeBound
  omega

/-- Split the tests into two lists, each shorter than its target dimension.
    Nonzero annihilators on the two sides defeat every test in the split. -/
theorem detector_lower [FiniteDimensional F₂ L] [FiniteDimensional F₂ R]
    {m : Nat} (checks : Fin m → Detector L R) (detects : Detects checks)
    (lpos : 0 < finrank F₂ L) (rpos : 0 < finrank F₂ R) :
    finrank F₂ L + finrank F₂ R - 1 ≤ m := by
  by_contra below
  let k := min m (finrank F₂ L - 1)
  have km : k ≤ m := min_le_left _ _
  have kl : k < finrank F₂ L := by
    have bound : k ≤ finrank F₂ L - 1 := min_le_right _ _
    omega
  have kr : m - k < finrank F₂ R := by
    change m - min m (finrank F₂ L - 1) < finrank F₂ R
    omega
  let leftIndex (i : Fin k) : Fin m := ⟨i.val, i.isLt.trans_le km⟩
  let rightIndex (i : Fin (m - k)) : Fin m := ⟨k + i.val, by have := i.isLt; omega⟩
  obtain ⟨x, nonzeroX, zeroX⟩ := nonzero_annihilator (fun i => (checks (leftIndex i)).1)
    (by simpa using kl)
  obtain ⟨y, nonzeroY, zeroY⟩ := nonzero_annihilator (fun i => (checks (rightIndex i)).2)
    (by simpa using kr)
  obtain ⟨i, hitX, hitY⟩ := detects x y nonzeroX nonzeroY
  by_cases left : i.val < k
  · have index : leftIndex ⟨i.val, left⟩ = i := Fin.ext rfl
    have zero := zeroX ⟨i.val, left⟩
    rw [index, hitX] at zero
    exact one_ne_zero zero
  · let j : Fin (m - k) := ⟨i.val - k, by have := i.isLt; omega⟩
    have index : rightIndex j = i := Fin.ext (by dsimp [rightIndex, j]; omega)
    have zero := zeroY j
    rw [index, hitY] at zero
    exact one_ne_zero zero

theorem flat_separated_by_one {V : Type} [AddCommGroup V] [Module F₂ V]
    (p : Flat V) (avoidsZero : ¬ p.Has 0) :
    ∃ form : Dual F₂ V, ∀ x, p.Has x → form x = 1 := by
  have outside : p.center ∉ p.direction := by
    intro inside
    apply avoidsZero
    change 0 - p.center ∈ p.direction
    simpa using p.direction.neg_mem inside
  obtain ⟨form, notZero, mapsToZero⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
  have centerOne := (bit_cases (form p.center)).resolve_left notZero
  refine ⟨form, fun x hx => ?_⟩
  have member : form (x - p.center) ∈ p.direction.map form := ⟨_, hx, rfl⟩
  rw [mapsToZero, Submodule.mem_bot, map_sub, sub_eq_zero] at member
  exact member.trans centerOne

/-- Allow each rejecting clause to be an arbitrary affine flat. Projecting
    it to each side and separating zero enlarges it to a sound detector. -/
theorem arbitrary_flat_cover_lower [FiniteDimensional F₂ L] [FiniteDimensional F₂ R]
    {m : Nat} (parts : Fin m → Flat (L × R))
    (exactCover : ∀ (x : L) (y : R), (∃ i, (parts i).Has (x, y)) ↔ x ≠ 0 ∧ y ≠ 0)
    (lpos : 0 < finrank F₂ L) (rpos : 0 < finrank F₂ R) :
    finrank F₂ L + finrank F₂ R - 1 ≤ m := by
  have supported (i : Fin m) : ∃ d : Detector L R, ∀ x y, (parts i).Has (x, y) → Hits d x y := by
    let left := LinearMap.fst F₂ L R
    let right := LinearMap.snd F₂ L R
    obtain ⟨f, hf⟩ := flat_separated_by_one ((parts i).map left) (by
      rintro projected
      obtain ⟨⟨x, y⟩, belongs, zero⟩ := (Flat.has_map left _ _).mp projected
      exact ((exactCover x y).mp ⟨i, belongs⟩).1 zero)
    obtain ⟨g, hg⟩ := flat_separated_by_one ((parts i).map right) (by
      rintro projected
      obtain ⟨⟨x, y⟩, belongs, zero⟩ := (Flat.has_map right _ _).mp projected
      exact ((exactCover x y).mp ⟨i, belongs⟩).2 zero)
    exact ⟨(f, g), fun x y member => ⟨
      hf x ((Flat.has_map left _ _).mpr ⟨(x, y), member, rfl⟩),
      hg y ((Flat.has_map right _ _).mpr ⟨(x, y), member, rfl⟩)⟩⟩
  choose checks selected using supported
  refine detector_lower checks (fun x y hx hy => ?_) lpos rpos
  obtain ⟨i, belongs⟩ := (exactCover x y).mpr ⟨hx, hy⟩
  exact ⟨i, selected i x y belongs⟩

section Compile

variable {V : Type} [AddCommGroup V] [Module F₂ V]

abbrev Word (n : Nat) := Fin n → F₂
abbrev TestPair (r s : Nat) := Word r × Word s

def dot {n : Nat} (mask values : Word n) : F₂ := ∑ i, mask i * values i

def syndrome {n : Nat} (rows : Fin n → V × F₂) (x : Witness V) : Word n :=
  fun i => x (rows i).1 - (rows i).2

def mixedEquation {n : Nat} (rows : Fin n → V × F₂) (mask : Word n) : V × F₂ :=
  (∑ i, mask i • (rows i).1, (∑ i, mask i * (rows i).2) + 1)

theorem mixedEquation_exact {n : Nat} (rows : Fin n → V × F₂) (mask : Word n)
    (x : Witness V) : x (mixedEquation rows mask).1 = (mixedEquation rows mask).2 ↔
      dot mask (syndrome rows x) = 1 := by
  simp only [mixedEquation, dot, syndrome, map_sum, map_smul, smul_eq_mul, mul_sub,
    Finset.sum_sub_distrib]
  rw [sub_eq_iff_eq_add, add_comm (1 : F₂)]

def compilePairs {r s : Nat} (left : Fin r → V × F₂) (right : Fin s → V × F₂)
    (checks : List (TestPair r s)) : List (Equations V) :=
  checks.map fun check => [mixedEquation left check.1, mixedEquation right check.2]

def CoversPairs {r s : Nat} (checks : List (TestPair r s)) : Prop :=
  ∀ x y, x ≠ 0 → y ≠ 0 → ∃ check ∈ checks, dot check.1 x = 1 ∧ dot check.2 y = 1

@[simp] theorem dot_zero {n : Nat} (mask : Word n) : dot mask 0 = 0 := by simp [dot]

theorem compilePairs_exact {r s : Nat} (left : Fin r → V × F₂) (right : Fin s → V × F₂)
    (checks : List (TestPair r s)) (covers : CoversPairs checks) (x : Witness V) :
    Admits (compilePairs left right checks) x ↔ syndrome left x = 0 ∨ syndrome right x = 0 := by
  unfold Admits compilePairs
  simp only [List.forall_mem_map, holds_cons, holds_nil, and_true, mixedEquation_exact]
  constructor
  · intro admits
    by_contra! both
    obtain ⟨check, present, hits⟩ := covers _ _ both.1 both.2
    exact admits check present hits
  · rintro (leftZero | rightZero) check _ ⟨leftOne, rightOne⟩
    · rw [leftZero, dot_zero] at leftOne
      exact zero_ne_one leftOne
    · rw [rightZero, dot_zero] at rightOne
      exact zero_ne_one rightOne

theorem compilePairs_length {r s : Nat} (left : Fin r → V × F₂) (right : Fin s → V × F₂)
    (checks : List (TestPair r s)) : (compilePairs left right checks).length = checks.length := by
  simp [compilePairs]

theorem compressed_pivot_exact {r s : Nat} (f : List (Equations (F₂ × V)))
    (shared : List (Equations V)) (left : Fin r → V × F₂) (right : Fin s → V × F₂)
    (branches : ∀ x bit, Admits f (lift bit x) ↔ Admits shared x ∧
      (if bit = 0 then syndrome left x = 0 else syndrome right x = 0))
    (checks : List (TestPair r s)) (covers : CoversPairs checks) (x : Witness V) :
    Admits (shared ++ compilePairs left right checks) x ↔ ∃ bit, Admits f (lift bit x) := by
  change (∀ e ∈ shared ++ compilePairs left right checks, ¬ Holds e x) ↔ _
  rw [List.forall_mem_append]
  change Admits shared x ∧ Admits (compilePairs left right checks) x ↔ _
  rw [compilePairs_exact left right checks covers]
  constructor
  · rintro ⟨same, zero | one⟩
    · exact ⟨0, (branches x 0).mpr ⟨same, by simpa using zero⟩⟩
    · exact ⟨1, (branches x 1).mpr ⟨same, by simpa using one⟩⟩
  · rintro ⟨b, source⟩
    obtain ⟨same, test⟩ := (branches x b).mp source
    rcases bit_cases b with hb | hb
    · exact ⟨same, Or.inl (by simpa [hb] using test)⟩
    · exact ⟨same, Or.inr (by simpa [hb] using test)⟩

end Compile

section Ordinary

def OrdinaryRejects {I : Type} (c : List (I × F₂)) (x : I → F₂) : Prop :=
  ∀ lit ∈ c, x lit.1 ≠ lit.2

private theorem one_changed_coordinate {I : Type} (c : List (I × F₂)) (good bad : I → F₂)
    (i : I) (satisfies : ¬ OrdinaryRejects c good) (rejects : OrdinaryRejects c bad)
    (same : ∀ j, j ≠ i → good j = bad j) : (i, good i) ∈ c := by
  classical
  have witness : ∃ lit ∈ c, good lit.1 = lit.2 := by
    by_contra! absent
    exact satisfies absent
  obtain ⟨⟨j, value⟩, member, holds⟩ := witness
  have equal : j = i := by
    by_contra different
    exact rejects (j, value) member ((same j different).symm.trans holds)
  subst j
  simpa only [holds] using member

/-- The Cartesian pair clauses are size-optimal over the original coordinates
    for this union of two coordinate subspaces. Ordinary clauses may have any width. -/
theorem ordinary_cover_lower {r s m : Nat} (parts : Fin m → List ((Fin r ⊕ Fin s) × F₂))
    (exactCover : ∀ x : Word r, ∀ y : Word s,
      (∃ i, OrdinaryRejects (parts i) (Sum.elim x y)) ↔ x ≠ 0 ∧ y ≠ 0) :
    r * s ≤ m := by
  let left (i : Fin r) : Word r := Pi.single i 1
  let right (j : Fin s) : Word s := Pi.single j 1
  have different {n : Nat} (i : Fin n) : (Pi.single i 1 : Word n) ≠ 0 := by
    intro zero
    have atOne := congrFun zero i
    simp at atOne
  have excluded (p : Fin r × Fin s) :
      ∃ i, OrdinaryRejects (parts i) (Sum.elim (left p.1) (right p.2)) :=
    (exactCover _ _).mpr ⟨different p.1, different p.2⟩
  choose key denies using excluded
  have neededLeft (p : Fin r × Fin s) : (Sum.inl p.1, 0) ∈ parts (key p) := by
    apply one_changed_coordinate _ (Sum.elim 0 (right p.2))
      (Sum.elim (left p.1) (right p.2)) (Sum.inl p.1)
    · intro rejects
      exact ((exactCover 0 (right p.2)).mp ⟨key p, rejects⟩).1 rfl
    · exact denies p
    · intro i h
      rcases i with k | k
      · have ne : k ≠ p.1 := fun same => h (congrArg Sum.inl same)
        simp [left, Pi.single_eq_of_ne ne]
      · rfl
  have neededRight (p : Fin r × Fin s) : (Sum.inr p.2, 0) ∈ parts (key p) := by
    apply one_changed_coordinate _ (Sum.elim (left p.1) 0)
      (Sum.elim (left p.1) (right p.2)) (Sum.inr p.2)
    · intro rejects
      exact ((exactCover (left p.1) 0).mp ⟨key p, rejects⟩).2 rfl
    · exact denies p
    · intro i h
      rcases i with k | k
      · rfl
      · have ne : k ≠ p.2 := fun same => h (congrArg Sum.inr same)
        simp [right, Pi.single_eq_of_ne ne]
  have injective : Function.Injective key := by
    intro p q same
    apply Prod.ext
    · have present := neededLeft p
      rw [same] at present
      have no := denies q _ present
      change left q.1 p.1 ≠ 0 at no
      by_contra different
      exact no (by simp [left, Pi.single_eq_of_ne different])
    · have present := neededRight p
      rw [same] at present
      have no := denies q _ present
      change right q.2 p.2 ≠ 0 at no
      by_contra different
      exact no (by simp [right, Pi.single_eq_of_ne different])
  simpa using Fintype.card_le_of_injective key injective

end Ordinary

end AffinePairedCover

#print axioms AffinePairedCover.detector_lower
#print axioms AffinePairedCover.arbitrary_flat_cover_lower
#print axioms AffinePairedCover.compilePairs_exact
#print axioms AffinePairedCover.compressed_pivot_exact
#print axioms AffinePairedCover.ordinary_cover_lower
