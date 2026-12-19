import AffineVolumeSAT

/-! A projected affine piece comes with a power-of-two multiplicity. Signed
    sums of pieces can therefore be projected without expanding assignments. -/

namespace AffineWeightedProjection

open AffinePivotDefect AffineUnionProjection AffineVolumeSAT Module
open scoped BigOperators

variable {V W : Type} [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]

def fibreKernel (p : Flat V) (observe : V →ₗ[F₂] W) : Submodule F₂ p.direction :=
  LinearMap.ker (observe.comp p.direction.subtype)

noncomputable def fibre [Fintype V] (p : Flat V) (observe : V →ₗ[F₂] W)
    (target : W) : Finset V := by
  classical
  exact (points p).filter (fun x => observe x = target)

theorem mem_fibre [Fintype V] (p : Flat V) (observe : V →ₗ[F₂] W) (target : W) (x : V) :
    x ∈ fibre p observe target ↔ p.Has x ∧ observe x = target := by
  classical
  simp [fibre, mem_points]

open Classical in
theorem fibre_card [Fintype V] [FiniteDimensional F₂ V]
    (p : Flat V) (observe : V →ₗ[F₂] W) (target : W) :
    (fibre p observe target).card =
      (if (p.map observe).Has target then 2 ^ finrank F₂ (fibreKernel p observe) else 0) := by
  classical
  by_cases inImage : (p.map observe).Has target
  · rw [ite_eq_left inImage]
    obtain ⟨c, hc, exactC⟩ := (Flat.has_map observe p target).mp inImage
    let equiv : ↥(fibre p observe target) ≃ fibreKernel p observe :=
      { toFun := fun x =>
          ⟨⟨x.val - c, (p.recenter hc).mp ((mem_fibre p observe target _).mp x.property).1⟩, by
            apply LinearMap.mem_ker.mpr
            change observe (x.val - c) = 0
            rw [map_sub, exactC, ((mem_fibre p observe target _).mp x.property).2, sub_self]⟩
        invFun := fun d => ⟨c + d.val.val, (mem_fibre p observe target _).mpr ⟨
          (p.recenter hc).mpr (by
            rw [show c + d.val.val - c = d.val.val by abel]
            exact d.val.property),
          by
            have zero : observe d.val.val = 0 := LinearMap.mem_ker.mp d.property
            rw [map_add, exactC, zero, add_zero]⟩⟩
        left_inv := fun x => Subtype.ext (by
          change c + (x.val - c) = x.val
          abel)
        right_inv := fun d => Subtype.ext (Subtype.ext (by
          change c + d.val.val - c = d.val.val
          abel)) }
    let basis := Module.finBasis F₂ (fibreKernel p observe)
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr equiv,
      Nat.card_congr basis.equivFun.toEquiv, Nat.card_eq_fintype_card,
      Fintype.card_fun, Fintype.card_fin, ZMod.card]
  · rw [ite_eq_right inImage]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x inside
    exact inImage ((Flat.has_map observe p target).mpr
      ⟨x, (mem_fibre p observe target x).mp inside⟩)

abbrev Terms (V : Type) [AddCommGroup V] [Module F₂ V] := List (Flat V × ℤ)

noncomputable def value (pieces : Terms V) (x : V) : ℤ := by
  classical
  exact (pieces.map (fun (p, w) => if p.Has x then w else 0)).sum

theorem collect_equal (p q : Flat V) (same : ∀ x, p.Has x ↔ q.Has x)
    (a b : ℤ) (tail : Terms V) (x : V) :
    value ((p, a) :: (q, b) :: tail) x = value ((p, a + b) :: tail) x := by
  classical
  simp only [value, List.map_cons, List.sum_cons, ← same x]
  by_cases h : p.Has x <;> simp [h, add_assoc]

theorem discard_zero (p : Flat V) (tail : Terms V) (x : V) :
    value ((p, 0) :: tail) x = value tail x := by
  classical
  simp [value]

noncomputable def project (observe : V →ₗ[F₂] W) (pieces : Terms V) : Terms W :=
  pieces.map fun (p, w) => (p.map observe, w * (2 : ℤ) ^ finrank F₂ (fibreKernel p observe))

noncomputable def marginal [Fintype V] (observe : V →ₗ[F₂] W)
    (f : V → ℤ) (target : W) : ℤ := by
  classical
  exact ∑ x : V, if observe x = target then f x else 0

private theorem marginal_single [Fintype V] [FiniteDimensional F₂ V]
    (observe : V →ₗ[F₂] W) (p : Flat V) (w : ℤ) (target : W) :
    value (project observe [(p, w)]) target =
      marginal observe (value [(p, w)]) target := by
  classical
  have filtered : (Finset.univ.filter (fun x : V => observe x = target ∧ p.Has x)) =
      fibre p observe target := by
    ext x
    simp [mem_fibre, and_comm]
  have onFibre : ∑ x : V, (if observe x = target then (if p.Has x then w else 0) else 0) =
      ∑ _x ∈ fibre p observe target, w := by
    rw [← filtered, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases exact : observe x = target <;> by_cases has : p.Has x <;>
      simp [exact, has]
  simp only [project, List.map_cons, List.map_nil, value, List.sum_cons, List.sum_nil, add_zero, marginal]
  rw [onFibre]
  simp only [Finset.sum_const, nsmul_eq_mul]
  rw [fibre_card]
  by_cases h : (p.map observe).Has target <;> simp [h, mul_comm]

theorem project_exact [Fintype V] [FiniteDimensional F₂ V]
    (observe : V →ₗ[F₂] W) (pieces : Terms V) (target : W) :
    value (project observe pieces) target = marginal observe (value pieces) target := by
  classical
  induction pieces with
  | nil => simp [project, value, marginal]
  | cons head tail ih =>
      obtain ⟨piece, w⟩ := head
      have value_append (S : Type) [AddCommGroup S] [Module F₂ S]
          (a b : Terms S) (x : S) : value (a ++ b) x = value a x + value b x := by
        simp [value]
      change value (project observe ([(piece, w)] ++ tail)) target =
        marginal observe (value ([(piece, w)] ++ tail)) target
      have append : project observe ([(piece, w)] ++ tail) =
          project observe [(piece, w)] ++ project observe tail := by simp [project]
      rw [append, value_append, ih, marginal_single]
      simp only [marginal, value_append]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : observe x = target <;> simp [h]

noncomputable def exclude (bad : Flat V) : Terms V → Terms V
  | [] => []
  | (p, w) :: tail =>
      (p, w) :: (match p.inter bad with
        | none => exclude bad tail
        | some q => (q, -w) :: exclude bad tail)

open Classical in
theorem exclude_exact (bad : Flat V) (pieces : Terms V) (x : V) :
    value (exclude bad pieces) x = if bad.Has x then 0 else value pieces x := by
  classical
  induction pieces with
  | nil => simp [exclude, value]
  | cons head tail prior =>
      obtain ⟨p, w⟩ := head
      cases h : p.inter bad with
      | none =>
          have misses : ¬ (p.Has x ∧ bad.Has x) := by
            intro both
            obtain ⟨q, eq, _⟩ := (Flat.inter_exact p bad x).mpr both
            rw [h] at eq
            contradiction
          simp only [exclude, h, value, List.map_cons, List.sum_cons] at prior ⊢
          rw [prior]
          by_cases a : p.Has x <;> by_cases b : bad.Has x <;> simp_all
      | some q =>
          have exact : q.Has x ↔ p.Has x ∧ bad.Has x := by
            simpa only [h, Option.some.injEq, exists_eq_left'] using Flat.inter_exact p bad x
          simp only [exclude, h, value, List.map_cons, List.sum_cons] at prior ⊢
          rw [prior, exact]
          by_cases a : p.Has x <;> by_cases b : bad.Has x <;> simp_all

end AffineWeightedProjection

#print axioms AffineWeightedProjection.fibre_card
#print axioms AffineWeightedProjection.collect_equal
#print axioms AffineWeightedProjection.discard_zero
#print axioms AffineWeightedProjection.project_exact
#print axioms AffineWeightedProjection.exclude_exact
