import AffinePivotDefect
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Subspace quotients record simultaneous affine restrictions. Only
    nonzero projected directions contribute to the residual defect. -/

namespace AffineBatchProjection

open AffinePivotDefect Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

theorem add_self_zero (v : V) : v + v = 0 := calc
  v + v = ((1 : F₂) + 1) • v := by rw [add_smul, one_smul]
  _ = 0 := by rw [show (1 : F₂) + 1 = 0 by decide, zero_smul]

theorem quotient_eq_zero (H : Submodule F₂ V) (v : V) : H.mkQ v = 0 ↔ v ∈ H := by
  rw [← LinearMap.mem_ker, Submodule.ker_mkQ]

theorem quotient_eq_of_sum_mem (H : Submodule F₂ V) {u v : V} (h : u + v ∈ H) :
    H.mkQ u = H.mkQ v := by
  have projected := (quotient_eq_zero H (u + v)).mpr h
  rw [map_add] at projected
  exact add_right_cancel (projected.trans (add_self_zero (H.mkQ v)).symm)

open Classical in
noncomputable def projectedRows (H : Submodule F₂ V) (s : Finset V) : Finset (V ⧸ H) :=
  (s.image H.mkQ).erase 0

theorem mem_projectedRows (H : Submodule F₂ V) (s : Finset V) (v : V ⧸ H) :
    v ∈ projectedRows H s ↔ v ≠ 0 ∧ ∃ r ∈ s, H.mkQ r = v := by
  classical
  simp [projectedRows]

theorem projected_span (H : Submodule F₂ V) (s : Finset V) :
    Submodule.span F₂ (projectedRows H s : Set (V ⧸ H)) =
      (Submodule.span F₂ (s : Set V)).map H.mkQ := by
  classical
  rw [← Submodule.span_image]
  simp [projectedRows, Finset.coe_erase, Finset.coe_image]

theorem map_rank_balance (W H : Submodule F₂ V) [Module.Finite F₂ W] :
    finrank F₂ (W.map H.mkQ) + finrank F₂ (W ⊓ H : Submodule F₂ V) = finrank F₂ W := by
  let f := H.mkQ.comp W.subtype
  have rangeEq : LinearMap.range f = W.map H.mkQ := by
    ext v
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u.val, u.property, hu⟩
    · rintro ⟨u, hu, hv⟩
      exact ⟨⟨u, hu⟩, hv⟩
  have kerMap : (LinearMap.ker f).map W.subtype = W ⊓ H := by
    ext v
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property, (quotient_eq_zero H u.val).mp (LinearMap.mem_ker.mp hu)⟩
    · rintro ⟨hw, hh⟩
      exact ⟨⟨v, hw⟩, LinearMap.mem_ker.mpr ((quotient_eq_zero H v).mpr hh), rfl⟩
  have count := f.finrank_range_add_finrank_ker
  rw [rangeEq, ← Submodule.finrank_map_subtype_eq W (LinearMap.ker f), kerMap] at count
  exact count

theorem rank_balance (H : Submodule F₂ V) (s : Finset V) :
    finrank F₂ (Submodule.span F₂ (projectedRows H s : Set (V ⧸ H))) +
      finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) =
        finrank F₂ (Submodule.span F₂ (s : Set V)) := by
  rw [projected_span]
  exact map_rank_balance _ _

/-- Count loss as the number of rows beyond a single representative of each
    nonzero quotient direction. The defect drops iff this loss exceeds
    the rank lost on the active span. -/
theorem defect_drop_iff (H : Submodule F₂ V) (s : Finset V) :
    defect (projectedRows H s) < defect s ↔
      (projectedRows H s).card +
        finrank F₂ (Submodule.span F₂ (s : Set V) ⊓ H : Submodule F₂ V) < s.card := by
  have rank := rank_balance H s
  have oldBound := finrank_span_finset_le_card (R := F₂) s
  have newBound := finrank_span_finset_le_card (R := F₂) (projectedRows H s)
  change finrank F₂ (Submodule.span F₂ (s : Set V)) ≤ s.card at oldBound
  change finrank F₂ (Submodule.span F₂ (projectedRows H s : Set (V ⧸ H))) ≤
    (projectedRows H s).card at newBound
  unfold defect
  omega

def specialize (H : Submodule F₂ V) (base : V →ₗ[F₂] F₂) (f : ClauseSet V) :
    ClauseSet (V ⧸ H) :=
  f.map (fun c => c.map (fun l => (H.mkQ l.1, l.2 - base l.1)))

theorem specialize_correct (H : Submodule F₂ V) (base : V →ₗ[F₂] F₂) (f : ClauseSet V)
    (x : (V ⧸ H) →ₗ[F₂] F₂) :
    Satisfied (specialize H base f) x ↔ Satisfied f (base + x.comp H.mkQ) := by
  unfold Satisfied specialize
  simp only [List.forall_mem_map]
  refine forall_congr' fun c => imp_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨l, member, value⟩
    obtain ⟨original, originalMember, rfl⟩ := List.mem_map.mp member
    refine ⟨original, originalMember, ?_⟩
    change base original.1 + x (H.mkQ original.1) = original.2
    change x (H.mkQ original.1) = original.2 - base original.1 at value
    rw [value]
    abel
  · rintro ⟨l, member, value⟩
    refine ⟨(H.mkQ l.1, l.2 - base l.1), List.mem_map.mpr ⟨l, member, rfl⟩, ?_⟩
    change x (H.mkQ l.1) = l.2 - base l.1
    change base l.1 + x (H.mkQ l.1) = l.2 at value
    rw [← value]
    abel

/-- Exact witness transfer for a simultaneous assignment to the pivot
    subspace. The offsets come from any extension of that assignment. -/
theorem batch_branch_exact (H : Submodule F₂ V) (base : V →ₗ[F₂] F₂) (f : ClauseSet V) :
    (∃ x, Satisfied f x ∧ ∀ v ∈ H, x v = base v) ↔
      ∃ y, Satisfied (specialize H base f) y := by
  constructor
  · rintro ⟨x, sat, agrees⟩
    have vanishes : H ≤ LinearMap.ker (x - base) := by
      intro v member
      apply LinearMap.mem_ker.mpr
      change x v - base v = 0
      rw [agrees v member, sub_self]
    let y := H.liftQ (x - base) vanishes
    have recovers : base + y.comp H.mkQ = x := by
      apply LinearMap.ext
      intro v
      change base v + y (H.mkQ v) = x v
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
      change base v + (x v - base v) = x v
      abel
    exact ⟨y, (specialize_correct H base f y).mpr (recovers.symm ▸ sat)⟩
  · rintro ⟨y, sat⟩
    refine ⟨_, (specialize_correct H base f y).mp sat, ?_⟩
    intro v member
    change base v + y (H.mkQ v) = base v
    rw [(quotient_eq_zero H v).mpr member, map_zero, add_zero]

/-- The relevant budget for repeated batches is cumulative dimension along
    a branch. A batch of dimension h may create 2^h subproblems. -/
theorem batch_node_budget {remaining h : Nat} (positive : 0 < h) (fits : h ≤ remaining) :
    1 + 2 ^ h * nodeBudget (remaining - h) ≤ nodeBudget remaining := by
  have two : 2 ≤ 2 ^ h := by
    simpa using (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) positive : 2 ^ 1 ≤ 2 ^ h)
  have power : 0 < 2 ^ (remaining - h + 1) := Nat.two_pow_pos _
  have equality :
      2 ^ h * (2 ^ (remaining - h + 1) - 1) + 2 ^ h = 2 ^ (remaining + 1) := calc
    _ = 2 ^ h * ((2 ^ (remaining - h + 1) - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
    _ = 2 ^ h * 2 ^ (remaining - h + 1) := by
      congr 1
      omega
    _ = 2 ^ (h + (remaining - h + 1)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ (remaining + 1) := by congr 1; omega
  unfold nodeBudget
  omega

end AffineBatchProjection

#print axioms AffineBatchProjection.defect_drop_iff
#print axioms AffineBatchProjection.batch_branch_exact
#print axioms AffineBatchProjection.batch_node_budget
