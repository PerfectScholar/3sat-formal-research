import WideSelectorReduction
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The full affine hull after merging the repeated selectors in a ternary row. -/

namespace TernarySelectorHull

open AffinePivotDefect (F₂)
open AffineSubspace GuardedParityHull Finset
open scoped BigOperators

abbrev Bits (V : Type) := V → F₂
abbrev Selectors (C : Type) := C → Fin 3 → F₂
abbrev Point (V C : Type) := Assignment V C (Fin 3)
abbrev Literals (V C : Type) := C → Fin 3 → (Bits V →ᵃ[F₂] F₂)

variable {V C : Type}

def original (lits : Literals V C) : Set (Bits V) :=
  {x | ∀ c, ∃ i, lits c i x = 1}

def lifted (lits : Literals V C) : Set (Point V C) :=
  models (fun c i x => lits c i x = 1) (fun _ _ => True)

def liftedOver (lits : Literals V C) (sample : Set (Bits V)) : Set (Point V C) :=
  {a | a ∈ lifted lits ∧ a.1 ∈ sample}

def IsolatedOn (lits : Literals V C) (sample : Set (Bits V)) (c : C) (i : Fin 3) : Prop :=
  ∀ x ∈ sample, ∀ j, j ≠ i → lits c i x = 1 → lits c j x ≠ 1

def Isolated (lits : Literals V C) (c : C) (i : Fin 3) : Prop :=
  IsolatedOn lits (original lits) c i

def pairQuery (lits : Literals V C) (c : C) (i j : Fin 3) : Prop :=
  ∃ x ∈ original lits, lits c i x = 1 ∧ lits c j x = 1

theorem pairQuery_comm (lits : Literals V C) (c : C) (i j : Fin 3) :
    pairQuery lits c i j ↔ pairQuery lits c j i := by
  constructor <;> rintro ⟨x, hx, hi, hj⟩ <;> exact ⟨x, hx, hj, hi⟩

theorem isolated_iff_pair_queries (lits : Literals V C) (c : C) (i : Fin 3) :
    Isolated lits c i ↔ ∀ j, j ≠ i → ¬ pairQuery lits c i j := by
  constructor
  · intro alone j different
    rintro ⟨x, hx, hi, hj⟩
    exact alone x hx j different hi hj
  · intro noPair x hx j different hi hj
    exact noPair j different ⟨x, hx, hi, hj⟩

def unorderedProbes (C : Type) [Fintype C] : Finset (C × (Fin 3 × Fin 3)) :=
  Finset.univ.product (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2)

theorem probe_count (C : Type) [Fintype C] : (unorderedProbes C).card = Fintype.card C * 3 := by
  rw [unorderedProbes, Finset.product_eq_sprod, Finset.card_product, Finset.card_univ]
  have count : (Finset.univ.filter fun p : Fin 3 × Fin 3 => p.1 < p.2).card = 3 := by decide
  rw [count]

theorem projection_iff (lits : Literals V C) (x : Bits V) :
    (∃ s : Selectors C, (x, s) ∈ lifted lits) ↔ x ∈ original lits := by
  rw [lifted, GuardedParityHull.projection_iff]
  simp [original]

theorem projection_over_iff (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) (x : Bits V) :
    (∃ s : Selectors C, (x, s) ∈ liftedOver lits sample) ↔ x ∈ sample := by
  constructor
  · rintro ⟨s, _, hx⟩
    exact hx
  · intro hx
    obtain ⟨s, model⟩ := (projection_iff lits x).mpr (valid hx)
    exact ⟨s, model, hx⟩

@[simp] theorem liftedOver_original (lits : Literals V C) :
    liftedOver lits (original lits) = lifted lits := by
  apply Set.Subset.antisymm
  · exact fun _ h => h.1
  · exact fun a h => ⟨h, (projection_iff lits a.1).mp ⟨a.2, h⟩⟩

private theorem update_choice [DecidableEq C] (lits : Literals V C) (x : Bits V)
    (q : C → Fin 3) (available : ∀ k, lits k (q k) x = 1)
    (c : C) (i : Fin 3) (lit : lits c i x = 1) :
    (x, oneHot (Function.update q c i)) ∈ lifted lits := by
  apply oneHot_models
  intro k _
  by_cases same : k = c
  · subst k
    simpa using lit
  · simpa [same] using available k

theorem isolated_value_on (lits : Literals V C) {sample : Set (Bits V)}
    {a : Point V C} (holds : a ∈ lifted lits) (source : a.1 ∈ sample)
    {c : C} {i : Fin 3} (alone : IsolatedOn lits sample c i) :
    a.2 c i = lits c i a.1 := by
  have guard := holds.2
  rcases AffinePivotDefect.bit_cases (lits c i a.1) with litZero | litOne
  · rw [litZero]
    rcases AffinePivotDefect.bit_cases (a.2 c i) with zero | one
    · exact zero
    · have impossible := guard c i trivial one
      change lits c i a.1 = 1 at impossible
      simp [litZero] at impossible
  · have rowParity : ∑ j, a.2 c j = 1 := holds.1 c
    rw [Finset.sum_eq_single i] at rowParity
    · exact rowParity.trans litOne.symm
    · intro j _ different
      rcases AffinePivotDefect.bit_cases (a.2 c j) with zero | one
      · exact zero
      · exact (alone a.1 source j different litOne (guard c j trivial one)).elim
    · simp

theorem isolated_value (lits : Literals V C) {a : Point V C} (holds : a ∈ lifted lits)
    {c : C} {i : Fin 3} (alone : Isolated lits c i) :
    a.2 c i = lits c i a.1 :=
  isolated_value_on lits holds ((projection_iff lits a.1).mp ⟨a.2, holds⟩) alone

private theorem constant_on_hull {E : Type} [AddCommGroup E] [Module F₂ E]
    (f : E →ᵃ[F₂] F₂) (target : F₂) {t : Set E}
    (level : ∀ a ∈ t, f a = target) {a : E} (inside : a ∈ affineSpan F₂ t) : f a = target := by
  have le : affineSpan F₂ t ≤ (affineSpan F₂ ({target} : Set F₂)).comap f :=
    affineSpan_le.mpr fun y hy => (mem_affineSpan_singleton _ _).mpr (level y hy)
  exact (mem_affineSpan_singleton _ _).mp (le inside)

private theorem mem_hull_by_linear_levels {E : Type} [AddCommGroup E] [Module F₂ E]
    {t : Set E} (nonempty : t.Nonempty) (a : E)
    (level : ∀ (f : E →ₗ[F₂] F₂) (b : F₂), (∀ x ∈ t, f x = b) → f a = b) :
    a ∈ affineSpan F₂ t := by
  classical
  obtain ⟨base, baseMem⟩ := nonempty
  let hull := affineSpan F₂ t
  have baseHull : base ∈ hull := subset_affineSpan _ _ baseMem
  by_contra missing
  have outside : a - base ∉ hull.direction := fun hd => missing (by
    have h := vadd_mem_of_mem_direction hd baseHull
    change a - base + base ∈ hull at h
    simpa using h)
  obtain ⟨f, differs, vanishes⟩ :=
    Submodule.exists_dual_map_eq_bot_of_notMem outside inferInstance
  have agrees (x : E) (hx : x ∈ t) : f x = f base := by
    have dx : x - base ∈ hull.direction :=
      vsub_mem_direction (subset_affineSpan _ _ hx) baseHull
    have mapped : f (x - base) ∈ hull.direction.map f := ⟨x - base, dx, rfl⟩
    rwa [vanishes, Submodule.mem_bot, map_sub, sub_eq_zero] at mapped
  exact differs (by rw [map_sub, level f (f base) agrees, sub_self])

private def coordinate (c : C) (i : Fin 3) : Point V C →ₗ[F₂] F₂ where
  toFun a := a.2 c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem necessaryOn (lits : Literals V C) {sample : Set (Bits V)} {a : Point V C}
    (ha : a ∈ affineSpan F₂ (liftedOver lits sample)) :
    a.1 ∈ affineSpan F₂ sample ∧ a ∈ parityContext V C (Fin 3) ∧
      ∀ c i, IsolatedOn lits sample c i → a.2 c i = lits c i a.1 := by
  refine ⟨?_, ?_, ?_⟩
  · have hin : affineSpan F₂ (liftedOver lits sample) ≤ (affineSpan F₂ sample).comap
        (AffineMap.fst : Point V C →ᵃ[F₂] Bits V) := by
      apply affineSpan_le.mpr
      exact fun _ hp => subset_affineSpan _ _ hp.2
    exact hin ha
  · exact (affineSpan_le.mpr (fun p (hp : p ∈ liftedOver lits sample) => hp.1.1)) ha
  · intro c i alone
    let eqn : Point V C →ᵃ[F₂] F₂ :=
      (coordinate c i).toAffineMap - (lits c i).comp AffineMap.fst
    have result : eqn a = 0 := constant_on_hull eqn 0 (fun p hp => by
      change p.2 c i - lits c i p.1 = 0
      exact sub_eq_zero.mpr (isolated_value_on lits hp.1 hp.2 alone)) ha
    change a.2 c i - lits c i a.1 = 0 at result
    exact sub_eq_zero.mp result

theorem necessary (lits : Literals V C) {a : Point V C} (ha : a ∈ affineSpan F₂ (lifted lits)) :
    a.1 ∈ affineSpan F₂ (original lits) ∧ a ∈ parityContext V C (Fin 3) ∧
      ∀ c i, Isolated lits c i → a.2 c i = lits c i a.1 := by
  apply necessaryOn lits (sample := original lits)
  simpa using ha

theorem equation_iff_isolated (lits : Literals V C) (c : C) (i : Fin 3) :
    (∀ a ∈ affineSpan F₂ (lifted lits), a.2 c i = lits c i a.1) ↔ Isolated lits c i := by
  classical
  constructor
  · intro equation x source j different yesI yesJ
    choose q available using (show ∀ k, ∃ i, lits k i x = 1 from source)
    let q' := Function.update q c j
    have model : (x, oneHot q') ∈ lifted lits := update_choice lits x q available c j yesJ
    have inferred := equation (x, oneHot q') (subset_affineSpan _ _ model)
    simp [oneHot, q', Ne.symm different, yesI] at inferred
  · intro alone a ha
    exact (necessary lits ha).2.2 c i alone

def literalMap (atom : Cslib.Logic.PL.Literal V) : Bits V →ᵃ[F₂] F₂ :=
  let read : Bits V →ₗ[F₂] F₂ :=
    { toFun := fun x => x atom.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  if atom.2 then read.toAffineMap else AffineMap.const F₂ (Bits V) 1 - read.toAffineMap

theorem literalMap_one_iff (atom : Cslib.Logic.PL.Literal V) (x : Bits V) :
    literalMap atom x = 1 ↔ Cslib.Logic.PL.Literal.eval (AffineHullBlindCNF.decode x) atom = true := by
  cases atom with
  | mk v sign =>
    cases sign <;> rcases AffinePivotDefect.bit_cases (x v) with zero | one <;>
      simp [literalMap, AffineHullBlindCNF.decode, Cslib.Logic.PL.Literal.eval, *]

private theorem minority (w : Fin 3 → F₂) :
    ∃ b : F₂, ∃ p : Fin 3, ∃ d : F₂, ∀ i, w i = b + if i = p then d else 0 := by
  exact (show ∀ w : Fin 3 → F₂,
    ∃ b : F₂, ∃ p : Fin 3, ∃ d : F₂, ∀ i, w i = b + if i = p then d else 0 by decide) w

variable [Fintype C] [DecidableEq C]

private def pulse (c : C) (i : Fin 3) : Selectors C :=
  Pi.single c (Pi.single i 1)

private def weights (obs : Point V C →ₗ[F₂] F₂) (c : C) (i : Fin 3) : F₂ :=
  obs (0, pulse c i)

private theorem sum_pulses (s : Selectors C) : (∑ c, ∑ i, s c i • pulse c i) = s := by
  funext c i
  simp only [pulse, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single c]
  · simp [Pi.single_apply]
  · intro j _ different
    simp [Ne.symm different]
  · simp

private theorem score (obs : Point V C →ₗ[F₂] F₂) (a : Point V C)
    (b d : C → F₂) (p : C → Fin 3)
    (pattern : ∀ c i, weights obs c i = b c + if i = p c then d c else 0)
    (parity : a ∈ parityContext V C (Fin 3)) :
    obs a = obs (a.1, 0) + (∑ c, b c) + ∑ c, d c * a.2 c (p c) := by
  let sel : Selectors C →ₗ[F₂] F₂ := obs.comp (LinearMap.inr F₂ _ _)
  have splitPoint : a = (a.1, 0) + (0, a.2) := by
    apply Prod.ext <;> simp
  have part : obs (0, a.2) = ∑ c, ∑ i, a.2 c i * weights obs c i := by
    change sel a.2 = _
    conv_lhs => rw [← sum_pulses a.2, map_sum]
    simp [map_sum, weights, sel]
  have row (c : C) : (∑ i, a.2 c i * weights obs c i) = b c + d c * a.2 c (p c) := by
    simp_rw [pattern, mul_add]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    have even : ∑ i, a.2 c i = 1 := parity c
    rw [even, one_mul]
    congr 1
    simp [mul_comm]
  calc
    obs a = obs (a.1, 0) + obs (0, a.2) := by
      conv_lhs => rw [splitPoint, map_add]
    _ = obs (a.1, 0) + (∑ c, b c) + ∑ c, d c * a.2 c (p c) := by
      rw [part]
      simp_rw [row]
      rw [Finset.sum_add_distrib, add_assoc]

omit [Fintype C] in
private theorem chosen_difference (q : C → Fin 3) (c : C) (i j : Fin 3) :
    oneHot (Function.update q c i) - oneHot (Function.update q c j) = pulse c i - pulse c j := by
  funext k t
  by_cases same : k = c
  · subst k
    simp [oneHot, pulse]
  · simp [oneHot, pulse, Pi.single_apply, same]

omit [Fintype C] in
private theorem minority_isolated (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) (obs : Point V C →ₗ[F₂] F₂) (value : F₂)
    (constant : ∀ a ∈ liftedOver lits sample, obs a = value)
    (b d : C → F₂) (p : C → Fin 3)
    (pattern : ∀ c i, weights obs c i = b c + if i = p c then d c else 0)
    (c : C) (active : d c = 1) : IsolatedOn lits sample c (p c) := by
  classical
  intro x source j different first second
  choose q available using (show ∀ k, ∃ i, lits k i x = 1 from valid source)
  have eq : obs (x, oneHot (Function.update q c (p c))) =
      obs (x, oneHot (Function.update q c j)) :=
    (constant _ ⟨update_choice lits x q available c (p c) first, source⟩).trans
      (constant _ ⟨update_choice lits x q available c j second, source⟩).symm
  have difference :
      ((x, oneHot (Function.update q c (p c))) : Point V C) -
      (x, oneHot (Function.update q c j)) = (0, pulse c (p c)) - (0, pulse c j) := by
    apply Prod.ext
    · simp
    · exact chosen_difference q c (p c) j
  have zero : obs ((x, oneHot (Function.update q c (p c))) -
      (x, oneHot (Function.update q c j))) = 0 := by rw [map_sub, eq, sub_self]
  rw [difference, map_sub, sub_eq_zero] at zero
  change weights obs c (p c) = weights obs c j at zero
  rw [pattern c (p c), pattern c j] at zero
  simp [active, different] at zero

private def reducedScore (lits : Literals V C) (obs : Point V C →ₗ[F₂] F₂)
    (b d : C → F₂) (p : C → Fin 3) : Bits V →ᵃ[F₂] F₂ where
  toFun x := obs (x, 0) + (∑ c, b c) + ∑ c, d c * lits c (p c) x
  linear := obs.comp (LinearMap.inl F₂ _ _) + ∑ c, d c • (lits c (p c)).linear
  map_vadd' x v := by
    have first : obs (v + x, 0) = obs (v, 0) + obs (x, 0) := by
      change obs ((v, 0) + (x, 0)) = _
      rw [map_add]
    have litAdd (c : C) : lits c (p c) (v + x) =
        (lits c (p c)).linear v + lits c (p c) x := (lits c (p c)).map_vadd x v
    simp only [vadd_eq_add]
    rw [first]
    simp_rw [litAdd, mul_add, Finset.sum_add_distrib]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.inl_apply]
    abel

theorem mem_sample_hull_iff (lits : Literals V C) {sample : Set (Bits V)}
    (valid : sample ⊆ original lits) (a : Point V C) :
    a ∈ affineSpan F₂ (liftedOver lits sample) ↔
      a.1 ∈ affineSpan F₂ sample ∧ a ∈ parityContext V C (Fin 3) ∧
      ∀ c i, IsolatedOn lits sample c i → a.2 c i = lits c i a.1 := by
  classical
  refine ⟨necessaryOn lits, ?_⟩
  rintro ⟨sourceHull, parity, equations⟩
  have nonempty : (liftedOver lits sample).Nonempty := by
    by_contra! empty
    have noSource : sample = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨s, hs⟩ := (projection_over_iff lits valid x).mpr hx
      rw [empty] at hs
      exact hs
    rw [noSource, AffineSubspace.span_empty] at sourceHull
    exact Set.notMem_empty a.1 sourceHull
  apply mem_hull_by_linear_levels nonempty a
  intro obs value constant
  choose b p d pattern using fun c : C => minority (weights obs c)
  let reduced := reducedScore lits obs b d p
  have compare (y : Point V C) (yParity : y ∈ parityContext V C (Fin 3))
      (yEq : ∀ c i, IsolatedOn lits sample c i → y.2 c i = lits c i y.1) :
      obs y = reduced y.1 := by
    rw [score obs y b d p pattern yParity]
    change obs (y.1, 0) + (∑ c, b c) + (∑ c, d c * y.2 c (p c)) =
      obs (y.1, 0) + (∑ c, b c) + ∑ c, d c * lits c (p c) y.1
    congr 1
    apply Finset.sum_congr rfl
    intro c _
    rcases AffinePivotDefect.bit_cases (d c) with inactive | active
    · simp [inactive]
    · rw [yEq c (p c) (minority_isolated lits valid obs value constant b d p pattern c active)]
  have reducedConstant (x : Bits V) (hx : x ∈ sample) : reduced x = value := by
    obtain ⟨s, hs⟩ := (projection_over_iff lits valid x).mpr hx
    exact (compare (x, s) hs.1.1 (fun _ _ h => isolated_value_on lits hs.1 hx h)).symm.trans
      (constant _ hs)
  exact (compare a parity equations).trans (constant_on_hull reduced value reducedConstant sourceHull)

theorem mem_hull_iff (lits : Literals V C) (a : Point V C) :
    a ∈ affineSpan F₂ (lifted lits) ↔
      a.1 ∈ affineSpan F₂ (original lits) ∧ a ∈ parityContext V C (Fin 3) ∧
      ∀ c i, Isolated lits c i → a.2 c i = lits c i a.1 := by
  simpa [Isolated] using mem_sample_hull_iff lits (sample := original lits) (fun _ h => h) a

omit [Fintype C] in
theorem coactivation_witness (lits : Literals V C) {x : Bits V} (source : x ∈ original lits)
    (c : C) (i j : Fin 3) (different : j ≠ i) (yesJ : lits c j x = 1) :
    ∃ s : Selectors C, (x, s) ∈ lifted lits ∧ s c i = 0 := by
  classical
  choose q available using (show ∀ k, ∃ i, lits k i x = 1 from source)
  refine ⟨oneHot (Function.update q c j), update_choice lits x q available c j yesJ, ?_⟩
  simp [oneHot, Ne.symm different]

end TernarySelectorHull

#print axioms TernarySelectorHull.isolated_value
#print axioms TernarySelectorHull.isolated_iff_pair_queries
#print axioms TernarySelectorHull.probe_count
#print axioms TernarySelectorHull.equation_iff_isolated
#print axioms TernarySelectorHull.mem_sample_hull_iff
#print axioms TernarySelectorHull.mem_hull_iff
