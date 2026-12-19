import AffineWeightedProjection

/-! Exact streaming update for affine model counts. Each clause is applied
    before projecting away the directions unavailable to the suffix. -/

namespace AffineStream

open AffinePivotDefect AffineUnionProjection AffineWeightedProjection Module
open scoped BigOperators

variable {V W X : Type} [AddCommGroup V] [Module F₂ V]
  [AddCommGroup W] [Module F₂ W] [AddCommGroup X] [Module F₂ X]

theorem marginal_comp [Fintype V] [Fintype W] (observe : V →ₗ[F₂] W)
    (forget : W →ₗ[F₂] X) (weights : V → ℤ) (target : X) :
    marginal forget (marginal observe weights) target =
      marginal (forget.comp observe) weights target := by
  classical
  unfold marginal
  calc
    _ = ∑ y : W, ∑ x : V,
        if forget y = target then (if observe x = y then weights x else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : forget y = target <;> simp [h]
    _ = ∑ x : V, ∑ y : W,
        if forget y = target then (if observe x = y then weights x else 0) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ y : W, if y = observe x then (if forget (observe x) = target then weights x else 0)
            else 0 := by
          apply Finset.sum_congr rfl
          intro y _
          by_cases same : y = observe x
          · subst y
            simp
          · simp [same, Ne.symm same]
        _ = _ := by simp [LinearMap.comp_apply]

theorem marginal_condition [Fintype V] (observe : V →ₗ[F₂] W) (bad : W → Prop)
    [DecidablePred bad] (weights : V → ℤ) (target : W) :
    marginal observe (fun x => if bad (observe x) then 0 else weights x) target =
      if bad target then 0 else marginal observe weights target := by
  classical
  unfold marginal
  by_cases forbidden : bad target
  · rw [ite_eq_left forbidden]
    apply Finset.sum_eq_zero
    intro x _
    by_cases eq : observe x = target <;> simp [eq, forbidden]
  · rw [ite_eq_right forbidden]
    apply Finset.sum_congr rfl
    intro x _
    by_cases eq : observe x = target <;> simp [eq, forbidden]

/-- A signed summary with the correct incoming weights has the correct next
    weights after applying the clause and forgetting the expired coordinates. -/
theorem streaming_step_exact [Fintype V] [Fintype W] [FiniteDimensional F₂ W]
    (observe : V →ₗ[F₂] W) (forget : W →ₗ[F₂] X) (bad : Flat W)
    (weights : V → ℤ) (pieces : Terms W)
    (correct : ∀ x, value pieces x = marginal observe weights x) (target : X) :
    let _ : DecidablePred bad.Has := Classical.decPred _
    value (project forget (exclude bad pieces)) target =
      marginal (forget.comp observe) (fun x =>
        if bad.Has (observe x) then 0 else weights x) target := by
  classical
  change value (project forget (exclude bad pieces)) target = _
  rw [project_exact, ← marginal_comp]
  have eq : value (exclude bad pieces) =
      marginal observe (fun x => if bad.Has (observe x) then 0 else weights x) := by
    funext x
    rw [exclude_exact, correct, marginal_condition]
  rw [eq]

end AffineStream

#print axioms AffineStream.marginal_comp
#print axioms AffineStream.marginal_condition
#print axioms AffineStream.streaming_step_exact
