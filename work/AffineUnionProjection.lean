import AffineRelationContraction

/-! Joining and projecting finite unions of affine flats. The number of
    candidate intersections depends on the cover sizes. -/

namespace AffineUnionProjection

open AffinePivotDefect AffineScopeJoin Module

variable {V W X Y : Type}
  [AddCommGroup V] [Module F₂ V] [AddCommGroup W] [Module F₂ W]
  [AddCommGroup X] [Module F₂ X] [AddCommGroup Y] [Module F₂ Y]

structure Flat (V : Type) [AddCommGroup V] [Module F₂ V] where
  center : V
  direction : Submodule F₂ V

def Flat.Has (p : Flat V) (x : V) : Prop :=
  x - p.center ∈ p.direction

theorem Flat.center_has (p : Flat V) : p.Has p.center := by
  change p.center - p.center ∈ p.direction
  rw [sub_self]
  exact p.direction.zero_mem

theorem Flat.ternary (p : Flat V) {x y z : V} (hx : p.Has x) (hy : p.Has y)
    (hz : p.Has z) : p.Has (x - y + z) := by
  change x - y + z - p.center ∈ p.direction
  rw [show x - y + z - p.center =
    (x - p.center) - (y - p.center) + (z - p.center) by abel]
  exact p.direction.add_mem (p.direction.sub_mem hx hy) hz

def Flat.map (f : V →ₗ[F₂] W) (p : Flat V) : Flat W :=
  ⟨f p.center, p.direction.map f⟩

theorem Flat.has_map (f : V →ₗ[F₂] W) (p : Flat V) (y : W) :
    (p.map f).Has y ↔ ∃ x, p.Has x ∧ f x = y := by
  change y - f p.center ∈ p.direction.map f ↔ _
  constructor
  · rintro ⟨d, inDirection, maps⟩
    refine ⟨p.center + d, ?_, ?_⟩
    · change p.center + d - p.center ∈ p.direction
      rwa [show p.center + d - p.center = d by abel]
    · rw [map_add, maps]
      abel
  · rintro ⟨x, valid, rfl⟩
    exact ⟨x - p.center, valid, map_sub f _ _⟩

theorem Flat.recenter (p : Flat V) {x c : V} (hc : p.Has c) :
    p.Has x ↔ x - c ∈ p.direction := by
  constructor
  · intro hx
    have h := p.direction.sub_mem hx hc
    rwa [show x - p.center - (c - p.center) = x - c by abel] at h
  · intro hx
    have h := p.direction.add_mem hx hc
    rwa [show x - c + (c - p.center) = x - p.center by abel] at h

noncomputable def Flat.pull (f : V →ₗ[F₂] W) (p : Flat W) : Option (Flat V) := by
  classical
  exact if h : ∃ x, p.Has (f x) then some ⟨Classical.choose h, p.direction.comap f⟩ else none

theorem Flat.pull_exact (f : V →ₗ[F₂] W) (p : Flat W) (x : V) :
    (∃ q, p.pull f = some q ∧ q.Has x) ↔ p.Has (f x) := by
  classical
  unfold Flat.pull
  split
  · rename_i h
    simp only [Option.some.injEq, exists_eq_left']
    change f (x - Classical.choose h) ∈ p.direction ↔ p.Has (f x)
    rw [map_sub]
    exact (p.recenter (Classical.choose_spec h)).symm
  · rename_i h
    simp only [reduceCtorEq, false_and, exists_false, false_iff]
    exact fun holds => h ⟨x, holds⟩

noncomputable def Flat.inter (p q : Flat V) : Option (Flat V) := by
  classical
  exact if h : ∃ x, p.Has x ∧ q.Has x then
    some ⟨Classical.choose h, p.direction ⊓ q.direction⟩ else none

theorem Flat.inter_exact (p q : Flat V) (x : V) :
    (∃ r, p.inter q = some r ∧ r.Has x) ↔ p.Has x ∧ q.Has x := by
  classical
  unfold Flat.inter
  split
  · rename_i h
    simp only [Option.some.injEq, exists_eq_left']
    exact and_congr (p.recenter (Classical.choose_spec h).1).symm
      (q.recenter (Classical.choose_spec h).2).symm
  · rename_i h
    simp only [reduceCtorEq, false_and, exists_false, false_iff]
    exact fun holds => h ⟨x, holds⟩

def Covers (pieces : List (Flat V)) (x : V) : Prop :=
  ∃ p ∈ pieces, p.Has x

noncomputable def joinProject (left : V →ₗ[F₂] W) (right : V →ₗ[F₂] X) (out : V →ₗ[F₂] Y)
    (leftPieces : List (Flat W)) (rightPieces : List (Flat X)) : List (Flat Y) :=
  (leftPieces.filterMap (Flat.pull left)).flatMap fun p =>
    ((rightPieces.filterMap (Flat.pull right)).filterMap (p.inter ·)).map (Flat.map out)

theorem joinProject_exact (left : V →ₗ[F₂] W) (right : V →ₗ[F₂] X) (out : V →ₗ[F₂] Y)
    (lp : List (Flat W)) (rp : List (Flat X)) (y : Y) :
    Covers (joinProject left right out lp rp) y ↔
      ∃ x, Covers lp (left x) ∧ Covers rp (right x) ∧ out x = y := by
  constructor
  · rintro ⟨piece, member, fits⟩
    obtain ⟨p, hp, joined⟩ := List.mem_flatMap.mp member
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp joined
    obtain ⟨q, hq, intersection⟩ := List.mem_filterMap.mp hr
    obtain ⟨l, hl, pullL⟩ := List.mem_filterMap.mp hp
    obtain ⟨s, hs, pullR⟩ := List.mem_filterMap.mp hq
    obtain ⟨x, hasR, exactOut⟩ := (Flat.has_map out r y).mp fits
    obtain ⟨hasP, hasQ⟩ := (Flat.inter_exact p q x).mp ⟨r, intersection, hasR⟩
    exact ⟨x, ⟨l, hl, (Flat.pull_exact left l x).mp ⟨p, pullL, hasP⟩⟩,
      ⟨s, hs, (Flat.pull_exact right s x).mp ⟨q, pullR, hasQ⟩⟩, exactOut⟩
  · rintro ⟨x, ⟨l, hl, fitL⟩, ⟨s, hs, fitR⟩, exactOut⟩
    obtain ⟨p, pullL, hasP⟩ := (Flat.pull_exact left l x).mpr fitL
    obtain ⟨q, pullR, hasQ⟩ := (Flat.pull_exact right s x).mpr fitR
    obtain ⟨r, intersection, hasR⟩ := (Flat.inter_exact p q x).mpr ⟨hasP, hasQ⟩
    exact ⟨r.map out, List.mem_flatMap.mpr ⟨p, List.mem_filterMap.mpr ⟨l, hl, pullL⟩,
      List.mem_map.mpr ⟨r, List.mem_filterMap.mpr
        ⟨q, List.mem_filterMap.mpr ⟨s, hs, pullR⟩, intersection⟩, rfl⟩⟩,
        (Flat.has_map out r y).mpr ⟨x, hasR, exactOut⟩⟩

private theorem flatMap_length {A B : Type} (xs : List A) (f : A → List B) (k : ℕ)
    (bounded : ∀ x, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x rest prior =>
      simpa only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
        Nat.add_comm] using Nat.add_le_add (bounded x) prior

theorem joinProject_size (left : V →ₗ[F₂] W) (right : V →ₗ[F₂] X) (out : V →ₗ[F₂] Y)
    (lp : List (Flat W)) (rp : List (Flat X)) :
    (joinProject left right out lp rp).length ≤ lp.length * rp.length := by
  unfold joinProject
  refine (flatMap_length _ _ rp.length (fun p => ?_)).trans
    (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))
  rw [List.length_map]
  exact (List.length_filterMap_le _ _).trans (List.length_filterMap_le _ _)

/-- Extract the three restrictions as linear maps in the witness space. -/
def restriction {A B : Submodule F₂ V} (h : A ≤ B) : Section B →ₗ[F₂] Section A where
  toFun := restrict h
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem merge_boundary {L R : Submodule F₂ V}
    (B : Submodule F₂ (L ⊔ R : Submodule F₂ V))
    (lp : List (Flat (Section L))) (rp : List (Flat (Section R))) (sig : Section B) :
    Covers (joinProject (restriction (A := L) le_sup_left) (restriction (A := R) le_sup_right)
      B.subtype.dualMap lp rp) sig ↔
    ∃ f : Section (L ⊔ R), Covers lp (restrict le_sup_left f) ∧
      Covers rp (restrict le_sup_right f) ∧ f.comp B.subtype = sig :=
  joinProject_exact _ _ _ lp rp sig

end AffineUnionProjection

#print axioms AffineUnionProjection.Flat.inter_exact
#print axioms AffineUnionProjection.joinProject_exact
#print axioms AffineUnionProjection.joinProject_size
#print axioms AffineUnionProjection.merge_boundary
