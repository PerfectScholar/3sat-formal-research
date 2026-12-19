import AffineRelationContraction

/-! Projection of a factored relation across mixed linear directions. -/

namespace AffineMixedProjection

open AffineScopeJoin AffinePivotDefect AffineRelationContraction Module

variable {L R : Type} [AddCommGroup L] [Module F₂ L] [AddCommGroup R] [Module F₂ R]

def pureLeft (B : Submodule F₂ (L × R)) : Submodule F₂ B :=
  LinearMap.ker ((LinearMap.snd F₂ L R).comp B.subtype)

def pureRight (B : Submodule F₂ (L × R)) : Submodule F₂ B :=
  LinearMap.ker ((LinearMap.fst F₂ L R).comp B.subtype)

abbrev pure (B : Submodule F₂ (L × R)) := pureLeft B ⊔ pureRight B

def combine (B : Submodule F₂ (L × R)) (f : Witness L) (g : Witness R) : Section B :=
  (f.coprod g).comp B.subtype

def readLeft {B : Submodule F₂ (L × R)} (C : Submodule F₂ B)
    (f : Witness L) : Section C :=
  f.comp ((LinearMap.fst F₂ L R).comp (B.subtype.comp C.subtype))

def readRight {B : Submodule F₂ (L × R)} (C : Submodule F₂ B)
    (g : Witness R) : Section C :=
  g.comp ((LinearMap.snd F₂ L R).comp (B.subtype.comp C.subtype))

theorem combine_on {B : Submodule F₂ (L × R)} (C : Submodule F₂ B)
    (f : Witness L) (g : Witness R) :
    (combine B f g).comp C.subtype = readLeft C f + readRight C g := by
  apply LinearMap.ext
  intro x
  rfl

theorem ignores_pure_left (B : Submodule F₂ (L × R)) (g : Witness R) :
    readRight (pureLeft B) g = 0 := by
  apply LinearMap.ext
  intro x
  change g x.val.val.2 = 0
  have zero : x.val.val.2 = 0 := LinearMap.mem_ker.mp x.property
  rw [zero, map_zero]

theorem ignores_pure_right (B : Submodule F₂ (L × R)) (f : Witness L) :
    readLeft (pureRight B) f = 0 := by
  apply LinearMap.ext
  intro x
  change f x.val.val.1 = 0
  have zero : x.val.val.1 = 0 := LinearMap.mem_ker.mp x.property
  rw [zero, map_zero]

theorem pure_disjoint (B : Submodule F₂ (L × R)) :
    Disjoint (pureLeft B) (pureRight B) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x member
  have leftZero : x.val.1 = 0 := LinearMap.mem_ker.mp member.2
  have rightZero : x.val.2 = 0 := LinearMap.mem_ker.mp member.1
  exact (Submodule.mem_bot (R := F₂)).mpr (Subtype.ext (Prod.ext leftZero rightZero))

theorem pure_left_disjoint_right_mixed {B : Submodule F₂ (L × R)} {M : Submodule F₂ B}
    (complement : IsCompl (pure B) M) :
    Disjoint (pureLeft B) (pureRight B ⊔ M) := by
  rw [disjoint_iff]
  apply le_antisymm _ bot_le
  intro x inside
  obtain ⟨r, hr, m, hm, total⟩ := Submodule.mem_sup.mp inside.2
  have mIn : m ∈ pure B := by
    rw [show m = x - r by rw [← total, add_comm r m, add_sub_cancel_right]]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left inside.1) (Submodule.mem_sup_right hr)
  have mZero : m = 0 := Submodule.disjoint_def.mp complement.disjoint m mIn hm
  have rEq : r = x := by simpa [mZero] using total
  have xRight : x ∈ pureRight B := rEq ▸ hr
  exact (Submodule.mem_bot (R := F₂)).mpr
    (Submodule.disjoint_def.mp (pure_disjoint B) x inside.1 xRight)

def leftTest {B : Submodule F₂ (L × R)} (M : Submodule F₂ B) (good : Witness L → Prop)
    (sig : Section (pureLeft B)) (port : Section M) : Prop :=
  ∃ f, good f ∧ readLeft (pureLeft B) f = sig ∧ readLeft M f = port

def rightTest {B : Submodule F₂ (L × R)} (M : Submodule F₂ B) (good : Witness R → Prop)
    (sig : Section (pureRight B ⊔ M)) (port : Section M) : Prop :=
  ∃ g, good g ∧ readRight (pureRight B) g = restrict le_sup_left sig ∧
    readRight M g = restrict le_sup_right sig - port

/-- Only the signature on the complement to the two pure sides is enumerated.
    Within each case the two remaining tests have disjoint row spaces. -/
theorem mixed_exact {B : Submodule F₂ (L × R)} {M : Submodule F₂ B}
    (complement : IsCompl (pure B) M)
    (left : Witness L → Prop) (right : Witness R → Prop) (sig : Section B) :
    (∃ f g, left f ∧ right g ∧ combine B f g = sig) ↔
      ∃ port : Section M,
        leftTest M left (sig.comp (pureLeft B).subtype) port ∧
          rightTest M right (sig.comp (pureRight B ⊔ M).subtype) port := by
  have alongLeft (f : Witness L) (g : Witness R) :
      (combine B f g).comp (pureLeft B).subtype = readLeft (pureLeft B) f := by
    rw [combine_on, ignores_pure_left, add_zero]
  have alongRight (f : Witness L) (g : Witness R) :
      (combine B f g).comp (pureRight B).subtype = readRight (pureRight B) g := by
    rw [combine_on, ignores_pure_right, zero_add]
  constructor
  · rintro ⟨f, g, goodL, goodR, exactSig⟩
    refine ⟨readLeft M f, ⟨f, goodL, ?_, rfl⟩, ⟨g, goodR, ?_, ?_⟩⟩
    · rw [← exactSig, alongLeft]
    · change readRight (pureRight B) g = sig.comp (pureRight B).subtype
      rw [← exactSig, alongRight]
    · change readRight M g = sig.comp M.subtype - readLeft M f
      rw [← exactSig, combine_on]
      abel
  · rintro ⟨port, ⟨f, goodL, leftPure, getsPort⟩, ⟨g, goodR, rightPure, mixedPart⟩⟩
    refine ⟨f, g, goodL, goodR, ?_⟩
    have onLeft : (combine B f g).comp (pureLeft B).subtype =
        sig.comp (pureLeft B).subtype := (alongLeft f g).trans leftPure
    have onRight : (combine B f g).comp (pureRight B).subtype =
        sig.comp (pureRight B).subtype := (alongRight f g).trans rightPure
    have onMixed : (combine B f g).comp M.subtype = sig.comp M.subtype := by
      change readRight M g = sig.comp M.subtype - port at mixedPart
      rw [combine_on, getsPort, mixedPart]
      abel
    have vanish {C : Submodule F₂ B}
        (same : (combine B f g).comp C.subtype = sig.comp C.subtype) :
        C ≤ LinearMap.ker (combine B f g - sig) := by
      intro x hx
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (LinearMap.congr_fun same ⟨x, hx⟩))
    have all := sup_le (sup_le (vanish onLeft) (vanish onRight)) (vanish onMixed)
    rw [complement.sup_eq_top] at all
    apply LinearMap.ext
    intro x
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (all (Submodule.mem_top : x ∈ ⊤)))

/-- A retained space that splits along the cut needs no mixed cases. -/
theorem unmixed_exact {B : Submodule F₂ (L × R)} (splits : pure B = ⊤)
    (left : Witness L → Prop) (right : Witness R → Prop) (sig : Section B) :
    (∃ f g, left f ∧ right g ∧ combine B f g = sig) ↔
      (∃ f, left f ∧ readLeft (pureLeft B) f = sig.comp (pureLeft B).subtype) ∧
      (∃ g, right g ∧ readRight (pureRight B) g = sig.comp (pureRight B).subtype) := by
  have h : IsCompl (pure B) (⊥ : Submodule F₂ B) := splits.symm ▸ isCompl_top_bot
  have zero (w : Section (⊥ : Submodule F₂ B)) : w = 0 := by
    apply LinearMap.ext
    intro x
    have underlying := (Submodule.mem_bot (R := F₂)).mp x.property
    rw [show x = 0 from Subtype.ext underlying, map_zero, map_zero]
  rw [mixed_exact h left right sig]
  constructor
  · rintro ⟨_, ⟨f, goodL, pureL, _⟩, ⟨g, goodR, pureR, _⟩⟩
    exact ⟨⟨f, goodL, pureL⟩, ⟨g, goodR, pureR⟩⟩
  · rintro ⟨⟨f, goodL, pureL⟩, ⟨g, goodR, pureR⟩⟩
    refine ⟨0, ⟨f, goodL, pureL, zero _⟩, ⟨g, goodR, pureR, ?_⟩⟩
    change readRight (⊥ : Submodule F₂ B) g = sig.comp (⊥ : Submodule F₂ B).subtype - 0
    rw [sub_zero, zero (readRight _ g), zero (sig.comp _)]

theorem mixed_rank [FiniteDimensional F₂ (L × R)] {B : Submodule F₂ (L × R)}
    {M : Submodule F₂ B} (complement : IsCompl (pure B) M) :
    finrank F₂ (pureLeft B) + finrank F₂ (pureRight B) + finrank F₂ M = finrank F₂ B := by
  have pureCount := Submodule.finrank_sup_add_finrank_inf_eq (pureLeft B) (pureRight B)
  have bothCount := Submodule.finrank_sup_add_finrank_inf_eq (pure B) M
  rw [(pure_disjoint B).eq_bot, finrank_bot, add_zero] at pureCount
  rw [complement.sup_eq_top, complement.inf_eq_bot, finrank_top, finrank_bot, add_zero] at bothCount
  change finrank F₂ (pure B) = _ at pureCount
  rw [← pureCount]
  exact bothCount.symm

theorem projected_left_rank [FiniteDimensional F₂ (L × R)] {B : Submodule F₂ (L × R)}
    {M : Submodule F₂ B} (complement : IsCompl (pure B) M) :
    finrank F₂ (LinearMap.range ((LinearMap.fst F₂ L R).comp B.subtype)) =
      finrank F₂ (pureLeft B) + finrank F₂ M := by
  have nullity := ((LinearMap.fst F₂ L R).comp B.subtype).finrank_range_add_finrank_ker
  change _ + finrank F₂ (pureRight B) = finrank F₂ B at nullity
  have rank := mixed_rank complement
  omega

theorem projected_right_rank [FiniteDimensional F₂ (L × R)] {B : Submodule F₂ (L × R)}
    {M : Submodule F₂ B} (complement : IsCompl (pure B) M) :
    finrank F₂ (LinearMap.range ((LinearMap.snd F₂ L R).comp B.subtype)) =
      finrank F₂ (pureRight B) + finrank F₂ M := by
  have nullity := ((LinearMap.snd F₂ L R).comp B.subtype).finrank_range_add_finrank_ker
  change _ + finrank F₂ (pureLeft B) = finrank F₂ B at nullity
  have rank := mixed_rank complement
  omega

theorem port_count [FiniteDimensional F₂ (L × R)] {B : Submodule F₂ (L × R)}
    (M : Submodule F₂ B) : Nat.card (Section M) = 2 ^ finrank F₂ M :=
  AffineBoundaryTree.signature_count M

/-- Recursive case enumeration, charging an internal node for both tests in
    each mixed case. Leaf cost here is a single call to its own evaluator. -/
inductive CallTree
  | leaf
  | split (mixedRank : ℕ) (left right : CallTree)

def CallTree.nodes : CallTree → ℕ
  | .leaf => 1
  | .split _ left right => 1 + left.nodes + right.nodes

def CallTree.pathRank : CallTree → ℕ
  | .leaf => 0
  | .split rank left right => rank + max left.pathRank right.pathRank

def CallTree.calls : CallTree → ℕ
  | .leaf => 1
  | .split rank left right => 1 + 2 ^ rank * (left.calls + right.calls)

theorem CallTree.calls_le (tree : CallTree) : tree.calls ≤ tree.nodes * 2 ^ tree.pathRank := by
  induction tree with
  | leaf => decide
  | split rank left right ihL ihR =>
      let tail := max left.pathRank right.pathRank
      have leL : 2 ^ left.pathRank ≤ 2 ^ tail :=
        Nat.pow_le_pow_right (by decide) (le_max_left _ _)
      have leR : 2 ^ right.pathRank ≤ 2 ^ tail :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      have leftBound := ihL.trans (Nat.mul_le_mul_left left.nodes leL)
      have rightBound := ihR.trans (Nat.mul_le_mul_left right.nodes leR)
      have one : 1 ≤ 2 ^ (rank + tail) := Nat.one_le_iff_ne_zero.mpr (by positivity)
      change 1 + 2 ^ rank * (left.calls + right.calls) ≤
        (1 + left.nodes + right.nodes) * 2 ^ (rank + tail)
      calc
        _ ≤ 2 ^ (rank + tail) +
            2 ^ rank * (left.nodes * 2 ^ tail + right.nodes * 2 ^ tail) :=
          Nat.add_le_add one (Nat.mul_le_mul_left _ (Nat.add_le_add leftBound rightBound))
        _ = _ := by
          simp only [pow_add, Nat.mul_add, Nat.add_mul, Nat.one_mul]
          ac_rfl

end AffineMixedProjection

#print axioms AffineMixedProjection.mixed_exact
#print axioms AffineMixedProjection.unmixed_exact
#print axioms AffineMixedProjection.pure_left_disjoint_right_mixed
#print axioms AffineMixedProjection.mixed_rank
#print axioms AffineMixedProjection.projected_left_rank
#print axioms AffineMixedProjection.projected_right_rank
#print axioms AffineMixedProjection.port_count
#print axioms AffineMixedProjection.CallTree.calls_le
