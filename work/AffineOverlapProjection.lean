import AffineMixedProjection

/-! A product of two row spaces before identifying their common rows.
    Pulling back the requested boundary enforces both agreement and the target. -/

namespace AffineOverlapProjection

open AffineScopeJoin AffinePivotDefect AffineRelationContraction AffineMixedProjection Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]
variable {L R : Submodule F₂ V}

def addRows (L R : Submodule F₂ V) : L × R →ₗ[F₂] (L ⊔ R : Submodule F₂ V) :=
  (Submodule.inclusion le_sup_left).coprod (Submodule.inclusion le_sup_right)

theorem addRows_surjective (L R : Submodule F₂ V) : Function.Surjective (addRows L R) := by
  intro row
  obtain ⟨l, hl, r, hr, total⟩ := Submodule.mem_sup.mp row.property
  exact ⟨(⟨l, hl⟩, ⟨r, hr⟩), Subtype.ext total⟩

def pull (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) : Submodule F₂ (L × R) :=
  B.comap (addRows L R)

def toBoundary (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) : pull B →ₗ[F₂] B :=
  ((addRows L R).comp (pull B).subtype).codRestrict B (fun x => x.property)

theorem toBoundary_surjective (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    Function.Surjective (toBoundary B) := by
  intro b
  obtain ⟨x, hx⟩ := addRows_surjective L R b.val
  have inside : x ∈ pull B := by
    change addRows L R x ∈ B
    rw [hx]
    exact b.property
  exact ⟨⟨x, inside⟩, Subtype.ext hx⟩

private def duplicate (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    (L ⊓ R : Submodule F₂ V) →ₗ[F₂] pull B :=
  ((Submodule.inclusion inf_le_left).prod (Submodule.inclusion inf_le_right)).codRestrict
    (pull B) (fun d => by
      have zero : addRows L R (⟨d.val, d.property.1⟩, ⟨d.val, d.property.2⟩) = 0 :=
        Subtype.ext (AffineBatchProjection.add_self_zero d.val)
      change addRows L R (⟨d.val, d.property.1⟩, ⟨d.val, d.property.2⟩) ∈ B
      rw [zero]
      exact B.zero_mem)

private theorem duplicate_injective (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    Function.Injective (duplicate B) := by
  intro x y eq
  exact Subtype.ext (congrArg (fun z : pull B => z.val.1.val) eq)

private theorem duplicate_ker (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    LinearMap.range (duplicate B) = LinearMap.ker (toBoundary B) := by
  ext row
  constructor
  · rintro ⟨d, rfl⟩
    exact LinearMap.mem_ker.mpr (Subtype.ext (Subtype.ext
      (AffineBatchProjection.add_self_zero d.val)))
  · intro vanishes
    have zero : row.val.1.val + row.val.2.val = 0 := by
      exact congrArg (fun x : B => x.val.val) (LinearMap.mem_ker.mp vanishes)
    have equal : row.val.1.val = row.val.2.val :=
      add_right_cancel (zero.trans (AffineBatchProjection.add_self_zero row.val.2.val).symm)
    let d : (L ⊓ R : Submodule F₂ V) :=
      ⟨row.val.1.val, row.val.1.property,
        by rw [equal]; exact row.val.2.property⟩
    exact ⟨d, Subtype.ext (Prod.ext rfl (Subtype.ext equal))⟩

private theorem readings_from_join (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    (h : Section (L ⊔ R)) :
    combine (pull B) (restrict le_sup_left h) (restrict le_sup_right h) =
      (h.comp B.subtype).comp (toBoundary B) := by
  apply LinearMap.ext
  intro row
  let l : (L ⊔ R : Submodule F₂ V) := ⟨row.val.1.val, Submodule.mem_sup_left row.val.1.property⟩
  let r : (L ⊔ R : Submodule F₂ V) := ⟨row.val.2.val, Submodule.mem_sup_right row.val.2.property⟩
  change h l + h r = h (l + r)
  exact (map_add h l r).symm

/-- The same boundary condition simultaneously enforces overlap agreement. -/
theorem product_exact (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    (goodL : Section L → Prop) (goodR : Section R → Prop) (sig : Section B) :
    (∃ h : Section (L ⊔ R), goodL (restrict le_sup_left h) ∧
        goodR (restrict le_sup_right h) ∧ h.comp B.subtype = sig) ↔
      ∃ f g, goodL f ∧ goodR g ∧ combine (pull B) f g = sig.comp (toBoundary B) := by
  constructor
  · rintro ⟨h, hl, hr, target⟩
    exact ⟨_, _, hl, hr, (readings_from_join B h).trans
      (congrArg (fun y : Section B => y.comp (toBoundary B)) target)⟩
  · rintro ⟨f, g, hl, hr, target⟩
    have agree : restrict (A := L ⊓ R) inf_le_left f = restrict inf_le_right g := by
      apply LinearMap.ext
      intro d
      have eq := LinearMap.congr_fun target (duplicate B d)
      have zero : toBoundary B (duplicate B d) = 0 :=
        LinearMap.mem_ker.mp (by
          rw [← duplicate_ker]
          exact ⟨d, rfl⟩)
      change f ⟨d.val, d.property.1⟩ + g ⟨d.val, d.property.2⟩ =
        sig (toBoundary B (duplicate B d)) at eq
      rw [zero, map_zero] at eq
      exact add_right_cancel
        (eq.trans (AffineBatchProjection.add_self_zero (g ⟨d.val, d.property.2⟩)).symm)
    obtain ⟨h, l, r⟩ := glue f g agree
    refine ⟨h, l.symm ▸ hl, r.symm ▸ hr, ?_⟩
    have reading := readings_from_join B h
    rw [l, r] at reading
    have equiv := reading.symm.trans target
    apply LinearMap.ext
    intro x
    obtain ⟨y, same⟩ := toBoundary_surjective B x
    have value := LinearMap.congr_fun equiv y
    change (h.comp B.subtype) (toBoundary B y) = sig (toBoundary B y) at value
    rwa [same] at value

theorem overlap_cases_exact (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    {M : Submodule F₂ (pull B)} (complement : IsCompl (pure (pull B)) M)
    (goodL : Section L → Prop) (goodR : Section R → Prop) (sig : Section B) :
    let target := sig.comp (toBoundary B)
    (∃ h : Section (L ⊔ R), goodL (restrict le_sup_left h) ∧
        goodR (restrict le_sup_right h) ∧ h.comp B.subtype = sig) ↔
      ∃ key : Section M,
        leftTest M goodL (target.comp (pureLeft (pull B)).subtype) key ∧
          rightTest M goodR (target.comp (pureRight (pull B) ⊔ M).subtype) key :=
  (product_exact B goodL goodR sig).trans
    (mixed_exact complement goodL goodR (sig.comp (toBoundary B)))

theorem pull_rank [FiniteDimensional F₂ V] (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    finrank F₂ (pull B) = finrank F₂ B + finrank F₂ (L ⊓ R : Submodule F₂ V) := by
  have rankNullity := (toBoundary B).finrank_range_add_finrank_ker
  have overlapRank := (LinearEquiv.ofInjective (duplicate B) (duplicate_injective B)).finrank_eq
  rw [LinearMap.range_eq_top.mpr (toBoundary_surjective B), finrank_top, ← duplicate_ker,
    ← overlapRank] at rankNullity
  exact rankNullity.symm

def childLeft (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) : Submodule F₂ L :=
  LinearMap.range ((LinearMap.fst F₂ L R).comp (pull B).subtype)

def childRight (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) : Submodule F₂ R :=
  LinearMap.range ((LinearMap.snd F₂ L R).comp (pull B).subtype)

theorem childLeft_iff (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) (l : L) :
    l ∈ childLeft B ↔ ∃ r : R, addRows L R (l, r) ∈ B := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.2, y.property⟩
  · rintro ⟨r, inside⟩
    exact ⟨⟨(l, r), inside⟩, rfl⟩

theorem childRight_iff (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) (r : R) :
    r ∈ childRight B ↔ ∃ l : L, addRows L R (l, r) ∈ B := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y.val.1, y.property⟩
  · rintro ⟨l, inside⟩
    exact ⟨⟨(l, r), inside⟩, rfl⟩

def outsideBoundary (S O : Submodule F₂ V) : Submodule F₂ S := O.comap S.subtype

theorem left_boundary_from_outside (O : Submodule F₂ V) :
    childLeft (L := L) (R := R) (outsideBoundary (L ⊔ R) O) =
      outsideBoundary L (R ⊔ O) := by
  ext l
  rw [childLeft_iff]
  change (∃ r : R, l.val + r.val ∈ O) ↔ l.val ∈ R ⊔ O
  constructor
  · rintro ⟨r, fits⟩
    exact Submodule.mem_sup.mpr ⟨-r.val, R.neg_mem r.property, l.val + r.val, fits, by abel⟩
  · intro inside
    obtain ⟨r, hr, o, ho, sum⟩ := Submodule.mem_sup.mp inside
    refine ⟨⟨-r, R.neg_mem hr⟩, ?_⟩
    change l.val + -r ∈ O
    rw [← sum, show r + o + -r = o by abel]
    exact ho

theorem right_boundary_from_outside (O : Submodule F₂ V) :
    childRight (L := L) (R := R) (outsideBoundary (L ⊔ R) O) =
      outsideBoundary R (L ⊔ O) := by
  ext r
  rw [childRight_iff]
  change (∃ l : L, l.val + r.val ∈ O) ↔ r.val ∈ L ⊔ O
  constructor
  · rintro ⟨l, fits⟩
    exact Submodule.mem_sup.mpr ⟨-l.val, L.neg_mem l.property, l.val + r.val, fits, by abel⟩
  · intro inside
    obtain ⟨l, hl, o, ho, sum⟩ := Submodule.mem_sup.mp inside
    refine ⟨⟨-l, L.neg_mem hl⟩, ?_⟩
    change -l + r.val ∈ O
    rw [← sum, show -l + (l + o) = o by abel]
    exact ho

theorem mixed_rank_with_overlap [FiniteDimensional F₂ V]
    (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) {M : Submodule F₂ (pull B)}
    (complement : IsCompl (pure (pull B)) M) :
    finrank F₂ (pureLeft (pull B)) + finrank F₂ (pureRight (pull B)) + finrank F₂ M =
      finrank F₂ B + finrank F₂ (L ⊓ R : Submodule F₂ V) :=
  (mixed_rank complement).trans (pull_rank B)

theorem free_rank_balance [FiniteDimensional F₂ V]
    (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) {M : Submodule F₂ (pull B)}
    (complement : IsCompl (pure (pull B)) M) :
    finrank F₂ (L ⊔ R : Submodule F₂ V) - finrank F₂ B =
      (finrank F₂ L - finrank F₂ (childLeft B)) +
        (finrank F₂ R - finrank F₂ (childRight B)) + finrank F₂ M := by
  have related := mixed_rank_with_overlap B complement
  have left := projected_left_rank complement
  have right := projected_right_rank complement
  change finrank F₂ (childLeft B) = _ at left
  change finrank F₂ (childRight B) = _ at right
  have joined := Submodule.finrank_sup_add_finrank_inf_eq L R
  have boundL := Submodule.finrank_le (childLeft B)
  have boundR := Submodule.finrank_le (childRight B)
  have boundB := Submodule.finrank_le B
  omega

private theorem pureLeft_maps_injectively (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    Function.Injective ((toBoundary B).comp (pureLeft (pull B)).subtype) := by
  intro x y eq
  have xRight : x.val.val.2 = 0 := LinearMap.mem_ker.mp x.property
  have yRight : y.val.val.2 = 0 := LinearMap.mem_ker.mp y.property
  have same := congrArg (fun r : B => r.val.val) eq
  change x.val.val.1.val + x.val.val.2.val = y.val.val.1.val + y.val.val.2.val at same
  rw [xRight, yRight, Submodule.coe_zero, add_zero, add_zero] at same
  exact Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext same) (xRight.trans yRight.symm)))

private theorem pureRight_maps_injectively (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) :
    Function.Injective ((toBoundary B).comp (pureRight (pull B)).subtype) := by
  intro x y eq
  have xLeft : x.val.val.1 = 0 := LinearMap.mem_ker.mp x.property
  have yLeft : y.val.val.1 = 0 := LinearMap.mem_ker.mp y.property
  have same := congrArg (fun r : B => r.val.val) eq
  change x.val.val.1.val + x.val.val.2.val = y.val.val.1.val + y.val.val.2.val at same
  rw [xLeft, yLeft, Submodule.coe_zero, zero_add, zero_add] at same
  exact Subtype.ext (Subtype.ext (Prod.ext (xLeft.trans yLeft.symm) (Subtype.ext same)))

theorem child_rank_le_paid [FiniteDimensional F₂ V]
    (B : Submodule F₂ (L ⊔ R : Submodule F₂ V)) {M : Submodule F₂ (pull B)}
    (complement : IsCompl (pure (pull B)) M) :
    max (finrank F₂ (childLeft B)) (finrank F₂ (childRight B)) ≤
      finrank F₂ B + finrank F₂ M := by
  have leftRank := projected_left_rank complement
  have rightRank := projected_right_rank complement
  change finrank F₂ (childLeft B) = _ at leftRank
  change finrank F₂ (childRight B) = _ at rightRank
  have left := LinearMap.finrank_le_finrank_of_injective (pureLeft_maps_injectively B)
  have right := LinearMap.finrank_le_finrank_of_injective (pureRight_maps_injectively B)
  omega

end AffineOverlapProjection

#print axioms AffineOverlapProjection.product_exact
#print axioms AffineOverlapProjection.overlap_cases_exact
#print axioms AffineOverlapProjection.pull_rank
#print axioms AffineOverlapProjection.mixed_rank_with_overlap
#print axioms AffineOverlapProjection.free_rank_balance
#print axioms AffineOverlapProjection.child_rank_le_paid
#print axioms AffineOverlapProjection.left_boundary_from_outside
#print axioms AffineOverlapProjection.right_boundary_from_outside
