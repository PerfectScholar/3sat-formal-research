import AffineMixedProjection

/-! Translation periods of the child fibers give an exact advance reduction
    in the mixed directions needed to combine them. -/

namespace AffinePortQuotient

open AffinePivotDefect AffineRelationContraction AffineMixedProjection AffineScopeJoin Module

def SumFits {G : Type} [Add G] (left right : G → Prop) (target : G) : Prop :=
  ∃ a b, left a ∧ right b ∧ a + b = target

theorem sum_reads {G : Type} [AddCommGroup G] (left right : G → Prop) (target : G) :
    SumFits left right target ↔ ∃ a, left a ∧ right (target - a) := by
  constructor
  · rintro ⟨a, b, acceptedL, acceptedR, fits⟩
    have equal : target - a = b := by rw [← fits]; abel
    exact ⟨a, acceptedL, equal.symm ▸ acceptedR⟩
  · rintro ⟨a, acceptedL, acceptedR⟩
    exact ⟨a, target - a, acceptedL, acceptedR, by abel⟩

section Quotient

variable {W : Type} [AddCommGroup W] [Module F₂ W]

def imageIn (H : Submodule F₂ (Witness W)) (accepts : Witness W → Prop) :
    (Witness W ⧸ H) → Prop :=
  fun q => ∃ a, accepts a ∧ H.mkQ a = q

/-- Quotienting by the sum of any two certified child period spaces succeeds.
    Each child independently absorbs the corresponding part of the error. -/
theorem sum_quotient_exact (left right : Witness W → Prop)
    (P Q : Submodule F₂ (Witness W)) (leftOK : P ≤ periods left)
    (rightOK : Q ≤ periods right) (target : Witness W) :
    SumFits left right target ↔
      SumFits (imageIn (P ⊔ Q) left) (imageIn (P ⊔ Q) right)
        ((P ⊔ Q : Submodule F₂ (Witness W)).mkQ target) := by
  let H : Submodule F₂ (Witness W) := P ⊔ Q
  constructor
  · rintro ⟨a, b, acceptedL, acceptedR, exactSum⟩
    exact ⟨H.mkQ a, H.mkQ b, ⟨a, acceptedL, rfl⟩, ⟨b, acceptedR, rfl⟩,
      (map_add H.mkQ a b).symm.trans (congrArg H.mkQ exactSum)⟩
  · rintro ⟨_, _, ⟨a, acceptedL, rfl⟩, ⟨b, acceptedR, rfl⟩, imageSum⟩
    have vanish : H.mkQ (target - (a + b)) = 0 := by
      rw [map_sub, map_add, imageSum, sub_self]
    obtain ⟨p, hp, q, hq, shift⟩ := Submodule.mem_sup.mp
      ((AffineBatchProjection.quotient_eq_zero H _).mp vanish)
    refine ⟨a + p, b + q, (leftOK hp a).mpr acceptedL, (rightOK hq b).mpr acceptedR, ?_⟩
    calc
      (a + p) + (b + q) = (a + b) + (p + q) := by abel
      _ = target := by rw [shift]; abel

theorem child_periods_survive (left right : Witness W → Prop) :
    periods left ⊔ periods right ≤ periods (SumFits left right) := by
  intro shift member
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp member
  intro target
  constructor
  · rintro ⟨a, b, goodA, goodB, sum⟩
    have fixedA : left (a - p) := (hp (a - p)).mp (by
      rwa [show a - p + p = a by abel])
    have fixedB : right (b - q) := (hq (b - q)).mp (by
      rwa [show b - q + q = b by abel])
    refine ⟨a - p, b - q, fixedA, fixedB, ?_⟩
    calc
      _ = (a + b) - (p + q) := by abel
      _ = target := by rw [sum, add_sub_cancel_right]
  · rintro ⟨a, b, goodA, goodB, sum⟩
    refine ⟨a + p, b + q, (hp a).mpr goodA, (hq b).mpr goodB, ?_⟩
    calc
      _ = (a + b) + (p + q) := by abel
      _ = target + (p + q) := by rw [sum]

theorem quotient_cases [FiniteDimensional F₂ W] (H : Submodule F₂ (Witness W)) :
    Nat.card (Witness W ⧸ H) = 2 ^ (finrank F₂ W - finrank F₂ H) := by
  classical
  let basis := Module.finBasis F₂ (Witness W ⧸ H)
  have balance := Submodule.finrank_quotient_add_finrank H
  rw [Subspace.dual_finrank_eq] at balance
  have rankEq : finrank F₂ (Witness W ⧸ H) = finrank F₂ W - finrank F₂ H := by omega
  rw [Nat.card_congr basis.equivFun.toEquiv, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, ZMod.card, rankEq]

end Quotient

section Mixed

variable {L R : Type} [AddCommGroup L] [Module F₂ L] [AddCommGroup R] [Module F₂ R]
  {B : Submodule F₂ (L × R)} {M : Submodule F₂ B}

def leftFiber (M : Submodule F₂ B) (left : Witness L → Prop) (sig : Section B) :
    Section M → Prop :=
  leftTest M left (sig.comp (pureLeft B).subtype)

def rightFiber (M : Submodule F₂ B) (right : Witness R → Prop) (sig : Section B) :
    Section M → Prop :=
  fun port => ∃ g, right g ∧ readRight (pureRight B) g = sig.comp (pureRight B).subtype ∧
    readRight M g = port

theorem mixed_as_sum (complement : IsCompl (pure B) M)
    (left : Witness L → Prop) (right : Witness R → Prop) (sig : Section B) :
    (∃ f g, left f ∧ right g ∧ combine B f g = sig) ↔
      SumFits (G := Section M) (leftFiber M left sig) (rightFiber M right sig)
        (sig.comp M.subtype) := by
  rw [sum_reads]
  exact mixed_exact complement left right sig

end Mixed

/-- Two finite fibers with total cardinality above the ambient size sum to
    the entire space, whether or not either fiber has any period. -/
theorem density_full {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (left right : Finset G) (dense : Fintype.card G < left.card + right.card) (target : G) :
    SumFits (fun a => a ∈ left) (fun b => b ∈ right) target := by
  let reflected := right.image (fun b => target - b)
  have injective : Function.Injective (fun b : G => target - b) := by
    intro a b eq
    exact neg_injective (add_left_cancel (by simpa only [sub_eq_add_neg] using eq))
  have count : reflected.card = right.card := Finset.card_image_of_injective _ injective
  have common : (left ∩ reflected).Nonempty := by
    apply Finset.inter_nonempty_of_card_lt_card_add_card
      (s := Finset.univ) (t := left) (u := reflected) (Finset.subset_univ _) (Finset.subset_univ _)
    simpa only [Finset.card_univ, count] using dense
  obtain ⟨a, ha⟩ := common
  obtain ⟨inLeft, inReflected⟩ := Finset.mem_inter.mp ha
  obtain ⟨b, inRight, equal⟩ := Finset.mem_image.mp inReflected
  exact ⟨a, b, inLeft, inRight, by rw [← equal, sub_add_cancel]⟩

end AffinePortQuotient

#print axioms AffinePortQuotient.sum_reads
#print axioms AffinePortQuotient.sum_quotient_exact
#print axioms AffinePortQuotient.child_periods_survive
#print axioms AffinePortQuotient.quotient_cases
#print axioms AffinePortQuotient.mixed_as_sum
#print axioms AffinePortQuotient.density_full
