import AffinePairedGreedy
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Nat.Log

/-! Packing binary syndromes as polynomial coefficients gives a linear-size
paired cover. The product of two nonzero polynomials has fewer roots than
the number of selected evaluation positions.

For positive ranks r and s, choose d = ceil(log₂(r+s)), and use
ceil(r/d)+ceil(s/d)-1 evaluation points in the field of order 2^d.
The inner mask family has at most 5d pairs. Composing the local masks with
field evaluation gives at most 5(r+s+d-2) affine rejection clauses.

The reproducible constructor in affine_paired_cover.py represents the field
by binary polynomials modulo the first irreducible polynomial of degree d.
Trial division through possible factors of degree at most d/2 is polynomial
in 2^d. A greedy round scans at most 2^(2d) candidate masks and 2^(2d)
uncovered value pairs, each of d bits, for at most 5d rounds. The other
operations write and compose linear equations of polynomial length.
Since 2^d < 2(r+s), this gives a deterministic polynomial bit-cost
argument for one compression. Machine-time certification of the
executable implementation remains open.
-/

namespace AffinePairedEvaluation

open AffinePivotDefect AffinePairedCover AffinePairedGreedy AffineDecisionElimination Polynomial
open scoped BigOperators

theorem common_nonzero_evaluation {K : Type} [Field K] (points : Finset K)
    (p q : K[X]) (hp : p ≠ 0) (hq : q ≠ 0)
    (enough : p.natDegree + q.natDegree < points.card) :
    ∃ place ∈ points, p.eval place ≠ 0 ∧ q.eval place ≠ 0 := by
  classical
  let product := p * q
  have nonzero : product ≠ 0 := mul_ne_zero hp hq
  by_contra absent
  have allRoots : points ⊆ product.roots.toFinset := by
    intro place present
    rw [Multiset.mem_toFinset, mem_roots nonzero, IsRoot]
    change (p * q).eval place = 0
    rw [eval_mul, mul_eq_zero]
    by_contra neither
    exact absent ⟨place, present, fun h => neither (Or.inl h), fun h => neither (Or.inr h)⟩
  have bound := calc
    points.card ≤ product.roots.toFinset.card := Finset.card_le_card allRoots
    _ ≤ product.roots.card := Multiset.toFinset_card_le _
    _ ≤ product.natDegree := card_roots' _
    _ ≤ p.natDegree + q.natDegree := natDegree_mul_le
  exact (not_le_of_gt enough) bound

def dotLinear {r : Nat} (mask : Word r) : Word r →ₗ[F₂] F₂ where
  toFun := dot mask
  map_add' x y := by simp [dot, mul_add, Finset.sum_add_distrib]
  map_smul' a x := by
    simp only [dot, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring

private theorem reconstruct {r : Nat} (x : Word r) : ∑ i, x i • Pi.single i 1 = x := by
  classical
  ext j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ distinct
    simp [Pi.single_eq_of_ne distinct.symm]
  · simp

def pullMask {r d : Nat} (evaluate : Word r →ₗ[F₂] Word d) (mask : Word d) : Word r :=
  fun i => dot mask (evaluate (Pi.single i 1))

theorem pullMask_exact {r d : Nat} (evaluate : Word r →ₗ[F₂] Word d) (mask : Word d) (x : Word r) :
    dot (pullMask evaluate mask) x = dot mask (evaluate x) := by
  let f := (dotLinear mask).comp evaluate
  have expansion := congrArg f (reconstruct x)
  simp only [map_sum, map_smul, smul_eq_mul] at expansion
  change (∑ i, x i * dot mask (evaluate (Pi.single i 1))) = dot mask (evaluate x)
    at expansion
  change (∑ i, pullMask evaluate mask i * x i) = _
  simpa only [pullMask, mul_comm] using expansion

def evaluatedPairs {I : Type} {r s d : Nat} (points : List I)
    (left : I → Word r →ₗ[F₂] Word d) (right : I → Word s →ₗ[F₂] Word d)
    (inner : List (TestPair d d)) : List (TestPair r s) :=
  points.flatMap fun i => inner.map fun c => (pullMask (left i) c.1, pullMask (right i) c.2)

theorem evaluatedPairs_length {I : Type} {r s d : Nat} (points : List I)
    (left : I → Word r →ₗ[F₂] Word d) (right : I → Word s →ₗ[F₂] Word d)
    (inner : List (TestPair d d)) :
    (evaluatedPairs points left right inner).length = points.length * inner.length := by
  induction points with
  | nil => simp [evaluatedPairs]
  | cons head tail ih =>
    simp only [evaluatedPairs, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem evaluatedPairs_covers {I : Type} {r s d : Nat} (points : List I)
    (left : I → Word r →ₗ[F₂] Word d) (right : I → Word s →ₗ[F₂] Word d)
    (inner : List (TestPair d d)) (innerCovers : CoversPairs inner)
    (simultaneous : ∀ x y, x ≠ 0 → y ≠ 0 → ∃ i ∈ points, left i x ≠ 0 ∧ right i y ≠ 0) :
    CoversPairs (evaluatedPairs points left right inner) := by
  intro x y hx hy
  obtain ⟨i, present, leftNe, rightNe⟩ := simultaneous x y hx hy
  obtain ⟨test, member, leftOne, rightOne⟩ := innerCovers _ _ leftNe rightNe
  refine ⟨(pullMask (left i) test.1, pullMask (right i) test.2),
    List.mem_flatMap.mpr ⟨i, present, List.mem_map.mpr ⟨test, member, rfl⟩⟩, ?_⟩
  simpa only [pullMask_exact, Prod.fst, Prod.snd] using And.intro leftOne rightOne

section Field

variable {K : Type} [Field K] [Algebra F₂ K]

noncomputable def evalBits {r d : Nat} (bits : K ≃ₗ[F₂] Word d) (encode : Word r →ₗ[F₂] K[X])
    (atPoint : K) : Word r →ₗ[F₂] Word d :=
  bits.toLinearMap.comp (((leval atPoint).restrictScalars F₂).comp encode)

private theorem evalBits_nonzero {r d : Nat} (bits : K ≃ₗ[F₂] Word d)
    (encode : Word r →ₗ[F₂] K[X]) {atPoint : K} {x : Word r}
    (nonzero : (encode x).eval atPoint ≠ 0) : evalBits bits encode atPoint x ≠ 0 := by
  intro zero
  change bits ((encode x).eval atPoint) = 0 at zero
  apply nonzero
  exact bits.injective (zero.trans (map_zero bits).symm)

noncomputable def pad {r : Nat} (input : Word r) (i : Nat) : F₂ :=
  if inside : i < r then input ⟨i, inside⟩ else 0

noncomputable def pack {r k d : Nat} (bits : K ≃ₗ[F₂] Word d) :
    Word r →ₗ[F₂] (Fin k → K) := by
  let coord : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  let block (i : Fin k) : Word r →ₗ[F₂] Word d :=
    { toFun := fun x j => pad x (coord (i, j)).val
      map_add' := by
        intro x y
        ext j
        by_cases inside : (coord (i, j)).val < r <;> simp [pad, inside]
      map_smul' := by
        intro a x
        ext j
        by_cases inside : (coord (i, j)).val < r <;> simp [pad, inside] }
  exact LinearMap.pi fun i => bits.symm.toLinearMap.comp (block i)

private theorem pack_injective {r k d : Nat} (bits : K ≃ₗ[F₂] Word d)
    (fits : r ≤ k * d) : Function.Injective (pack (r := r) (k := k) bits) := by
  intro x y same
  funext i
  let coord : Fin k × Fin d ≃ Fin (k * d) := finProdFinEquiv
  let embedded : Fin (k * d) := Fin.castLE fits i
  let entry := coord.symm embedded
  let a := entry.1
  let b := entry.2
  have loc : (coord (a, b)).val = i.val := by
    change (coord (coord.symm embedded)).val = i.val
    rw [Equiv.apply_symm_apply]
    rfl
  have sameCoeff := congrFun same a
  change bits.symm (fun j => pad x (coord (a, j)).val) =
    bits.symm (fun j => pad y (coord (a, j)).val) at sameCoeff
  have sameEntry := congrFun (bits.symm.injective sameCoeff) b
  simpa [pad, loc, i.isLt] using sameEntry

noncomputable def packPoly {r k d : Nat} (bits : K ≃ₗ[F₂] Word d) :
    Word r →ₗ[F₂] K[X] := by
  classical
  exact ((ofFn k).restrictScalars F₂).comp (pack bits)

private theorem packPoly_injective {r k d : Nat} (bits : K ≃ₗ[F₂] Word d)
    (fits : r ≤ k * d) : Function.Injective (packPoly (r := r) (k := k) bits) := by
  classical
  exact (injective_ofFn k).comp (pack_injective bits fits)

private theorem packPoly_degree {r k d : Nat} (bits : K ≃ₗ[F₂] Word d)
    (positive : 0 < k) (x : Word r) : (packPoly (k := k) bits x).natDegree < k := by
  classical
  exact ofFn_natDegree_lt positive _

/-- Given enough distinct field evaluation points, the concatenated family
    has at most five test pairs per field bit per point. -/
theorem packed_evaluation_cover {r s k l d : Nat} (bits : K ≃ₗ[F₂] Word d)
    (points : Finset K) (fitLeft : r ≤ k * d) (fitRight : s ≤ l * d)
    (positiveL : 0 < k) (positiveR : 0 < l) (enough : k + l - 1 ≤ points.card) :
    ∃ checks : List (TestPair r s), checks.length ≤ points.card * (5 * d) ∧ CoversPairs checks := by
  classical
  let left := packPoly (r := r) (k := k) bits
  let right := packPoly (r := s) (k := l) bits
  obtain ⟨inner, innerSize, inside⟩ := inner_pairs d
  let checks := evaluatedPairs points.toList (evalBits bits left) (evalBits bits right) inner
  refine ⟨checks, ?_, evaluatedPairs_covers _ _ _ _ inside ?_⟩
  · rw [evaluatedPairs_length, Finset.length_toList]
    exact Nat.mul_le_mul_left _ innerSize
  · intro x y hx hy
    have nonzeroL : left x ≠ 0 := fun h => hx (packPoly_injective bits fitLeft (h.trans (map_zero left).symm))
    have nonzeroR : right y ≠ 0 := fun h => hy (packPoly_injective bits fitRight (h.trans (map_zero right).symm))
    have degreeLeft := packPoly_degree bits positiveL x
    have degreeRight := packPoly_degree bits positiveR y
    have degreeBound : (left x).natDegree + (right y).natDegree < points.card := by
      change (left x).natDegree < k at degreeLeft
      change (right y).natDegree < l at degreeRight
      omega
    obtain ⟨atPoint, present, hitL, hitR⟩ :=
      common_nonzero_evaluation points (left x) (right y) nonzeroL nonzeroR degreeBound
    exact ⟨atPoint, Finset.mem_toList.mpr present,
      evalBits_nonzero bits left hitL, evalBits_nonzero bits right hitR⟩

end Field

private def blocks (width degree : Nat) : Nat := (width - 1) / degree + 1

private theorem block_bounds {w d : Nat} (hw : 0 < w) (hd : 0 < d) :
    w ≤ blocks w d * d ∧ blocks w d * d < w + d ∧ blocks w d ≤ w := by
  have div := Nat.div_add_mod (w - 1) d
  have mod := Nat.mod_lt (w - 1) hd
  have le := Nat.div_le_self (w - 1) d
  unfold blocks
  rw [Nat.add_mul, Nat.one_mul]
  rw [Nat.mul_comm d] at div
  omega

theorem linear_paired_cover {r s d : Nat} (hr : 0 < r) (hs : 0 < s)
    (hd : d ≠ 0) (capacity : r + s ≤ 2 ^ d) :
    ∃ checks : List (TestPair r s), checks.length ≤ 5 * (r + s + d - 2) ∧ CoversPairs checks := by
  classical
  let K := GaloisField 2 d
  let _ : Fintype K := Fintype.ofFinite K
  let k := blocks r d
  let l := blocks s d
  have posK : 0 < k := Nat.succ_pos _
  have posL : 0 < l := Nat.succ_pos _
  have fieldSize : Fintype.card K = 2 ^ d :=
    (Nat.card_eq_fintype_card (α := K)).symm.trans (GaloisField.card 2 d hd)
  let bits : K ≃ₗ[F₂] Word d :=
    (Module.finBasisOfFinrankEq F₂ K (GaloisField.finrank 2 hd)).equivFun
  obtain ⟨fitsL, paddingL, blocksL⟩ := block_bounds hr (Nat.pos_of_ne_zero hd)
  obtain ⟨fitsR, paddingR, blocksR⟩ := block_bounds hs (Nat.pos_of_ne_zero hd)
  obtain ⟨points, _, cardPoints⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset K)) (n := k + l - 1) (by
      rw [Finset.card_univ, fieldSize]
      change k ≤ r at blocksL
      change l ≤ s at blocksR
      omega)
  obtain ⟨checks, size, covers⟩ :=
    packed_evaluation_cover bits points fitsL fitsR posK posL cardPoints.ge
  refine ⟨checks, size.trans ?_, covers⟩
  rw [cardPoints, show (k + l - 1) * (5 * d) = 5 * ((k + l - 1) * d) by ring]
  have capacityUsed : (k + l - 1) * d + d = k * d + l * d := by
    rw [← Nat.succ_mul, show (k + l - 1).succ = k + l by omega, Nat.add_mul]
  change k * d < r + d at paddingL
  change l * d < s + d at paddingR
  omega

theorem binary_linear_paired_cover {r s : Nat} (hr : 0 < r) (hs : 0 < s) :
    ∃ checks : List (TestPair r s),
      checks.length ≤ 5 * (r + s + Nat.clog 2 (r + s) - 2) ∧ CoversPairs checks := by
  have degreeNonzero := (Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < r + s)).ne'
  have capacity : r + s ≤ 2 ^ Nat.clog 2 (r + s) :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp le_rfl
  exact linear_paired_cover hr hs degreeNonzero capacity

theorem exists_linear_pivot {V : Type} [AddCommGroup V] [Module F₂ V] {r s : Nat}
    (hr : 0 < r) (hs : 0 < s) (f : List (Equations (F₂ × V))) (shared : List (Equations V))
    (left : Fin r → V × F₂) (right : Fin s → V × F₂)
    (branches : ∀ x bit, Admits f (lift bit x) ↔ Admits shared x ∧
      (if bit = 0 then syndrome left x = 0 else syndrome right x = 0)) :
    ∃ additional : List (Equations V),
      additional.length ≤ 5 * (r + s + Nat.clog 2 (r + s) - 2) ∧
      (∀ c ∈ additional, c.length = 2) ∧
      ∀ x, Admits (shared ++ additional) x ↔ ∃ bit, Admits f (lift bit x) := by
  obtain ⟨checks, size, cover⟩ := binary_linear_paired_cover hr hs
  refine ⟨compilePairs left right checks, (compilePairs_length _ _ _).trans_le size, ?_, ?_⟩
  · intro c present
    obtain ⟨check, _, rfl⟩ := List.mem_map.mp present
    rfl
  · exact compressed_pivot_exact f shared left right branches checks cover

end AffinePairedEvaluation

#print axioms AffinePairedEvaluation.common_nonzero_evaluation
#print axioms AffinePairedEvaluation.packed_evaluation_cover
#print axioms AffinePairedEvaluation.linear_paired_cover
#print axioms AffinePairedEvaluation.exists_linear_pivot
