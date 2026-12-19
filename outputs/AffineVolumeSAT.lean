import AffineUnionVolume
import AffineUnionFusion

/-! Counting the excluded affine pieces decides satisfiability and certifies
    exact collapse onto an affine hull. -/

namespace AffineVolumeSAT

open AffinePivotDefect AffineUnionProjection AffineUnionFusion AffineUnionVolume
  AffineRelationContraction Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

noncomputable def points [Fintype V] (r : Flat V) : Finset V := by
  classical
  exact Finset.univ.filter r.Has

theorem mem_points [Fintype V] (r : Flat V) (x : V) : x ∈ points r ↔ r.Has x := by
  classical
  simp [points]

theorem mem_union_points [Fintype V] [DecidableEq V] (pieces : List (Flat V)) (x : V) :
    x ∈ members (pieces.map points) ↔ Covers pieces x := by
  rw [mem_members]
  constructor
  · rintro ⟨t, ht, hx⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    exact ⟨p, hp, (mem_points p x).mp hx⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨points p, List.mem_map.mpr ⟨p, hp, rfl⟩, (mem_points p x).mpr hx⟩

theorem points_card [Fintype V] [FiniteDimensional F₂ V] (r : Flat V) :
    (points r).card = 2 ^ finrank F₂ r.direction := by
  classical
  let shift : ↥(points r) ≃ r.direction :=
    { toFun := fun x => ⟨x.val - r.center, (mem_points r _).mp x.property⟩
      invFun := fun d => ⟨r.center + d.val, (mem_points r _).mpr (by
        change r.center + d.val - r.center ∈ r.direction
        rw [show r.center + d.val - r.center = d.val by abel]
        exact d.property)⟩
      left_inv := by
        intro x
        apply Subtype.ext
        change r.center + (x.val - r.center) = x.val
        abel
      right_inv := by
        intro d
        apply Subtype.ext
        change r.center + d.val - r.center = d.val
        abel }
  let basis := Module.finBasis F₂ r.direction
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr shift,
    Nat.card_congr basis.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

def containingFlat (base : V) (pieces : List (Flat V)) : Flat V :=
  ⟨base, Submodule.span F₂ {v | ∃ p ∈ pieces, v ∈ p.direction ∨ v = p.center - base}⟩

theorem in_containingFlat (base : V) (pieces : List (Flat V)) (x : V)
    (belongs : Covers pieces x) : (containingFlat base pieces).Has x := by
  obtain ⟨p, hp, hx⟩ := belongs
  change x - base ∈ (containingFlat base pieces).direction
  have a : x - p.center ∈ (containingFlat base pieces).direction :=
    Submodule.subset_span ⟨p, hp, Or.inl hx⟩
  have b : p.center - base ∈ (containingFlat base pieces).direction :=
    Submodule.subset_span ⟨p, hp, Or.inr rfl⟩
  have added := (containingFlat base pieces).direction.add_mem a b
  rwa [show (x - p.center) + (p.center - base) = x - base by abel] at added

theorem hull_is_least (base : V) (pieces : List (Flat V)) (center : Covers pieces base)
    (bigger : Flat V) (covers : ∀ x, Covers pieces x → bigger.Has x) :
    Included (containingFlat base pieces) bigger := by
  apply (included_iff _ _).mpr
  have baseFits := covers base center
  refine ⟨baseFits, ?_⟩
  apply Submodule.span_le.mpr
  rintro u ⟨p, hp, dir | rfl⟩
  · exact ((included_iff p bigger).mp (fun _ inside => covers _ ⟨p, hp, inside⟩)).2 dir
  · exact (bigger.recenter baseFits).mp (covers _ ⟨p, hp, p.center_has⟩)

theorem hull_collapse_iff_volume [Fintype V] [FiniteDimensional F₂ V]
    (base : V) (pieces : List (Flat V)) :
    (∀ x, Covers pieces x ↔ (containingFlat base pieces).Has x) ↔
      letI : DecidableEq V := Classical.decEq V
      volume (collect (pieces.map points)) = (2 : ℤ) ^ finrank F₂ (containingFlat base pieces).direction := by
  classical
  have readPieces := mem_union_points pieces
  have contained : members (pieces.map points) ⊆ points (containingFlat base pieces) :=
    fun x hx => (mem_points _ _).mpr (in_containingFlat base pieces x ((readPieces x).mp hx))
  have equality :
      (∀ x, Covers pieces x ↔ (containingFlat base pieces).Has x) ↔
        members (pieces.map points) = points (containingFlat base pieces) := by
    simp only [Finset.ext_iff, readPieces, mem_points]
  rw [equality, covers_iff_volume _ _ contained, points_card, Nat.cast_pow, Nat.cast_ofNat]

def Rejects (c : Clause V) (f : Witness V) : Prop :=
  ∀ l ∈ c, f l.1 ≠ l.2

private theorem rejects_value {a b : F₂} (rejects : a ≠ b) : a = b + 1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    first | contradiction | decide

theorem rejects_ternary (c : Clause V) (a b d : Witness V)
    (ha : Rejects c a) (hb : Rejects c b) (hd : Rejects c d) : Rejects c (a - b + d) := by
  intro l hl
  change a l.1 - b l.1 + d l.1 ≠ l.2
  rw [rejects_value (ha l hl), rejects_value (hb l hl), sub_self, zero_add]
  exact hd l hl

theorem clause_rejects_flat (c : Clause V) :
    (¬ ∃ f, Rejects c f) ∨ ∃ p : Flat (Witness V), ∀ f, p.Has f ↔ Rejects c f := by
  classical
  by_cases found : ∃ f, Rejects c f
  · exact Or.inr ((ternary_iff_flat _).mpr ⟨found, rejects_ternary c⟩)
  · exact Or.inl found

noncomputable def rejectionPieces (formula : ClauseSet V) : List (Flat (Witness V)) := by
  classical
  exact formula.filterMap (fun c =>
    if h : ∃ p : Flat (Witness V), ∀ f, p.Has f ↔ Rejects c f then some (Classical.choose h) else none)

theorem rejects_cover_exact (formula : ClauseSet V) (f : Witness V) :
    Covers (rejectionPieces formula) f ↔ ¬ Satisfied formula f := by
  classical
  constructor
  · rintro ⟨p, member, inside⟩
    obtain ⟨c, hc, fromClause⟩ := List.mem_filterMap.mp member
    split at fromClause
    · rename_i found
      have rejected : Rejects c f := (Classical.choose_spec found f).mp
        (Option.some.inj fromClause ▸ inside)
      intro ok
      obtain ⟨lit, hl, good⟩ := ok c hc
      exact rejected lit hl good
    · contradiction
  · intro no
    unfold Satisfied at no
    push Not at no
    obtain ⟨c, hc, rejected⟩ := no
    have found : ∃ p : Flat (Witness V), ∀ f, p.Has f ↔ Rejects c f :=
      (clause_rejects_flat c).resolve_left (fun no => no ⟨f, rejected⟩)
    refine ⟨Classical.choose found, List.mem_filterMap.mpr ⟨c, hc, ?_⟩,
      (Classical.choose_spec found f).mpr rejected⟩
    rw [dite_eq_left found]

theorem rejection_size (formula : ClauseSet V) :
    (rejectionPieces formula).length ≤ formula.length := List.length_filterMap_le _ _

theorem satisfiable_iff_volume [Fintype (Witness V)] (formula : ClauseSet V) :
    (∃ f : Witness V, Satisfied formula f) ↔
      letI : DecidableEq (Witness V) := Classical.decEq (Witness V)
      volume (collect ((rejectionPieces formula).map points)) < Fintype.card (Witness V) := by
  classical
  let r := members ((rejectionPieces formula).map points)
  have identifies (f : Witness V) : f ∈ r ↔ ¬ Satisfied formula f := by
    exact (mem_union_points (rejectionPieces formula) f).trans (rejects_cover_exact formula f)
  rw [volume_exact, ← Finset.card_univ]
  norm_cast
  change (∃ f, Satisfied formula f) ↔ r.card < Finset.univ.card
  constructor
  · rintro ⟨f, fits⟩
    have fails : f ∉ r := fun h => (identifies f).mp h fits
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun equality => fails (equality.symm ▸ Finset.mem_univ _)⟩)
  · intro below
    obtain ⟨f, _, absent⟩ := Finset.exists_mem_notMem_of_card_lt_card below
    exact ⟨f, by_contra (fun h => absent ((identifies f).mpr h))⟩

/-- A surjective linear observation has the same number of completions for
    every observed value. -/
theorem count_preimage [FiniteDimensional F₂ V] {W : Type}
    [AddCommGroup W] [Module F₂ W] (observe : V →ₗ[F₂] W)
    (onto : Function.Surjective observe) (targets : Finset W) :
    Nat.card {x : V // observe x ∈ targets} =
      targets.card * 2 ^ finrank F₂ (LinearMap.ker observe) := by
  classical
  let lift (v : W) : V := Classical.choose (onto v)
  have observes (v : W) : observe (lift v) = v := Classical.choose_spec (onto v)
  have observes_sum (p : W) (k : LinearMap.ker observe) :
      observe (lift p + k.val) = p := by
    rw [map_add, observes, LinearMap.mem_ker.mp k.property, add_zero]
  let equiv : {x : V // observe x ∈ targets} ≃ targets × LinearMap.ker observe :=
    { toFun := fun x => (⟨observe x.val, x.property⟩, ⟨x.val - lift (observe x.val), by
        apply LinearMap.mem_ker.mpr
        rw [map_sub, observes, sub_self]⟩)
      invFun := fun pair => ⟨lift pair.1.val + pair.2.val, by
        rw [observes_sum]
        exact pair.1.property⟩
      left_inv := fun x => Subtype.ext (by
        change lift (observe x.val) + (x.val - lift (observe x.val)) = x.val
        abel)
      right_inv := by
        rintro ⟨p, k⟩
        apply Prod.ext <;> apply Subtype.ext
        · exact observes_sum p.val k
        · change lift p.val + k.val - lift (observe (lift p.val + k.val)) = k.val
          rw [observes_sum]
          abel }
  let basis := Module.finBasis F₂ (LinearMap.ker observe)
  have rankCount : Nat.card (LinearMap.ker observe) = 2 ^ finrank F₂ (LinearMap.ker observe) := by
    rw [Nat.card_congr basis.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
      Fintype.card_fin, ZMod.card]
  rw [Nat.card_congr equiv, Nat.card_prod, Nat.card_eq_fintype_card (α := ↥targets),
    Fintype.card_coe, rankCount]

theorem independent_counts_multiply [FiniteDimensional F₂ V] {L R : Type}
    [AddCommGroup L] [Module F₂ L] [AddCommGroup R] [Module F₂ R]
    (observe : V →ₗ[F₂] L × R) (onto : Function.Surjective observe)
    (left : Finset L) (right : Finset R) :
    Nat.card {x : V // observe x ∈ left ×ˢ right} =
      left.card * right.card * 2 ^ finrank F₂ (LinearMap.ker observe) := by
  rw [count_preimage observe onto, Finset.card_product]

end AffineVolumeSAT

#print axioms AffineVolumeSAT.points_card
#print axioms AffineVolumeSAT.hull_is_least
#print axioms AffineVolumeSAT.hull_collapse_iff_volume
#print axioms AffineVolumeSAT.rejects_cover_exact
#print axioms AffineVolumeSAT.satisfiable_iff_volume
#print axioms AffineVolumeSAT.independent_counts_multiply
