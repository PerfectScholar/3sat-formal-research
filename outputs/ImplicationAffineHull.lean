import AffineHullPropagation
import Mathlib.Logic.Relation

/-! Full affine span from single-coordinate changes, and exact implication equality. -/

namespace ImplicationAffineHull

open AffinePivotDefect (F₂ bit_cases)
open AffineSubspace
open scoped BigOperators

variable {A O : Type}

def Respects (edge : A → A → Prop) (x : A → F₂) : Prop :=
  ∀ a b, edge a b → x a = 1 → x b = 1

abbrev Reach (edge : A → A → Prop) := Relation.ReflTransGen edge

theorem respects_reach {edge : A → A → Prop} {x : A → F₂} (ok : Respects edge x)
    {a b : A} (path : Reach edge a b) (starts : x a = 1) : x b = 1 := by
  induction path with
  | refl => exact starts
  | tail _ h ih => exact ok _ _ h ih

theorem reach_iff_forces (edge : A → A → Prop) (a b : A) :
    Reach edge a b ↔ ∀ x, Respects edge x → x a = 1 → x b = 1 := by
  constructor
  · exact fun path _ ok h => respects_reach ok path h
  · intro forces
    classical
    let x : A → F₂ := fun w => if Reach edge a w then 1 else 0
    have ok : Respects edge x := by
      intro u v step uTrue
      have path : Reach edge a u := by
        by_contra absent
        simp [x, absent] at uTrue
      simp [x, path.tail step]
    have result := forces x ok (by simp [x, Relation.ReflTransGen.refl])
    by_contra absent
    simp [x, absent] at result

theorem strong_component_iff_equal (edge : A → A → Prop) (a b : A) :
    (Reach edge a b ∧ Reach edge b a) ↔ ∀ x, Respects edge x → x a = x b := by
  constructor
  · rintro ⟨forward, backward⟩ x ok
    rcases bit_cases (x a) with zero | one
    · rcases bit_cases (x b) with bz | bo
      · exact zero.trans bz.symm
      · exact (one_ne_zero ((respects_reach ok backward bo).symm.trans zero)).elim
    · exact one.trans (respects_reach ok forward one).symm
  · intro equal
    refine ⟨(reach_iff_forces edge a b).mpr ?_, (reach_iff_forces edge b a).mpr ?_⟩
    · exact fun x ok ha => (equal x ok).symm.trans ha
    · exact fun x ok hb => (equal x ok).trans hb

def componentSpace (representative : A → O) : Submodule F₂ (A → F₂) where
  carrier := {x | ∀ a b, representative a = representative b → x a = x b}
  zero_mem' := by
    change ∀ a b, representative a = representative b →
      (0 : A → F₂) a = (0 : A → F₂) b
    intro _ _ _
    rfl
  add_mem' := by
    intro x y hx hy a b same
    exact congrArg₂ (· + ·) (hx a b same) (hy a b same)
  smul_mem' := by
    intro s x hx a b same
    exact congrArg (s • ·) (hx a b same)

theorem implication_hull_is_component_space [Fintype O] [DecidableEq O]
    (edge : A → A → Prop) (representative : A → O) (section' : O → A)
    (rightInverse : Function.RightInverse section' representative)
    (exactClass : ∀ a b, representative a = representative b ↔
      Reach edge a b ∧ Reach edge b a) :
    affineSpan F₂ {x | Respects edge x} = (componentSpace representative).toAffineSubspace := by
  classical
  let hull := affineSpan F₂ {x | Respects edge x}
  have inside : hull ≤ (componentSpace representative).toAffineSubspace := by
    apply affineSpan_le.mpr
    intro x holds a b same
    exact (strong_component_iff_equal edge a b).mp ((exactClass a b).mp same) x holds
  have oneClass (c : O) : (fun u : A => if c = representative u then (1 : F₂) else 0)
      ∈ hull.direction := by
    let s := section' c
    let upper : A → F₂ := fun u => if Reach edge s u then 1 else 0
    let proper : A → F₂ := fun u => if Reach edge s u ∧ ¬ Reach edge u s then 1 else 0
    have upperOk : Respects edge upper := by
      intro u v step active
      have path : Reach edge s u := by
        by_contra missing
        simp [upper, missing] at active
      simp [upper, path.tail step]
    have properOk : Respects edge proper := by
      intro u v step active
      have path : Reach edge s u ∧ ¬ Reach edge u s := by
        by_contra missing
        simp [proper, missing] at active
      have noBack : ¬ Reach edge v s := fun back =>
        path.2 ((Relation.ReflTransGen.single step).trans back)
      simp [proper, path.1.tail step, noBack]
    have difference := AffineSubspace.vsub_mem_direction
      (show upper ∈ hull from subset_affineSpan _ _ upperOk)
      (show proper ∈ hull from subset_affineSpan _ _ properOk)
    have identifies : upper - proper = fun u => if c = representative u then 1 else 0 := by
      funext u
      have classIff : c = representative u ↔ Reach edge s u ∧ Reach edge u s := by
        rw [← rightInverse c]
        exact exactClass s u
      change upper u - proper u = _
      by_cases forward : Reach edge s u <;> by_cases back : Reach edge u s <;>
        simp [upper, proper, classIff, forward, back]
    change upper - proper ∈ hull.direction at difference
    rwa [identifies] at difference
  apply le_antisymm inside
  intro x fits
  have equals : ∀ a b, representative a = representative b → x a = x b := fits
  have expansion : (∑ c : O, x (section' c) •
      ((fun u : A => if c = representative u then (1 : F₂) else 0) : A → F₂)) = x := by
    funext u
    rw [Finset.sum_apply]
    simp [equals (section' (representative u)) u (rightInverse (representative u))]
  have difference : x ∈ hull.direction := by
    rw [← expansion]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (oneClass c)
  have origin : (0 : A → F₂) ∈ hull := by
    apply subset_affineSpan _ _
    simp [Respects]
  have lift := AffineSubspace.vadd_mem_of_mem_direction difference origin
  simpa using lift

theorem span_top_of_toggles [Fintype A] [DecidableEq A] (models : Set (A → F₂))
    (nonempty : models.Nonempty)
    (toggle : ∀ i : A, ∃ x ∈ models, ∃ y ∈ models, y - x = (Pi.single i 1 : A → F₂)) :
    affineSpan F₂ models = ⊤ := by
  let hull := affineSpan F₂ models
  have units (i : A) : (Pi.single i 1 : A → F₂) ∈ hull.direction := by
    obtain ⟨x, hx, y, hy, identity⟩ := toggle i
    have diff := AffineSubspace.vsub_mem_direction
      (show y ∈ hull from subset_affineSpan _ _ hy) (show x ∈ hull from subset_affineSpan _ _ hx)
    change y - x ∈ hull.direction at diff
    rwa [identity] at diff
  have directionTop : hull.direction = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    have expand : (∑ i : A, x i • (Pi.single i 1 : A → F₂)) = x := by
      funext j
      rw [Finset.sum_apply]
      simp [Pi.single_apply]
    rw [← expand]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (units i))
  obtain ⟨center, centerIn⟩ := nonempty
  apply eq_top_iff.mpr
  intro x _
  have diff : x - center ∈ hull.direction := by simp [directionTop]
  have reached := AffineSubspace.vadd_mem_of_mem_direction diff
    (show center ∈ hull from subset_affineSpan _ _ centerIn)
  change x - center + center ∈ hull at reached
  simpa only [sub_add_cancel] using reached

def Model {M : Type} (edge : A → A → Prop) (rows : Set M)
    (occurrence : M → Fin 3 → A) (target : M → Fin 3 → F₂) (x : A → F₂) : Prop :=
  Respects edge x ∧ ∀ c ∈ rows, ∃ i, x (occurrence c i) = target c i

theorem separated_dag_full_hull [Fintype A] [DecidableEq A] [DecidableEq O] {M : Type}
    (edge : A → A → Prop) (rows : Set M) (occurrence : M → Fin 3 → A)
    (target : M → Fin 3 → F₂) (owner : A → O) (rank : A → Nat) (base : O → F₂)
    (edgeLocal : ∀ a b, edge a b → owner a = owner b ∧ rank a < rank b)
    (alts : ∀ c ∈ rows, owner (occurrence c 0) ≠ owner (occurrence c 1))
    (seeds : ∀ c ∈ rows, ∀ i, base (owner (occurrence c i)) = target c i) :
    affineSpan F₂ {x | Model edge rows occurrence target x} = ⊤ := by
  let background : A → F₂ := base ∘ owner
  have seed : Model edge rows occurrence target background := by
    constructor
    · intro a b step ha
      change base (owner a) = 1 at ha
      change base (owner b) = 1
      rwa [← (edgeLocal a b step).1]
    · exact fun c hc => ⟨0, seeds c hc 0⟩
  apply span_top_of_toggles _ ⟨background, seed⟩
  intro pivot
  let vary (flipped : Bool) (x : A) : F₂ :=
    if owner x = owner pivot then
      if rank pivot < rank x ∨ (flipped = true ∧ x = pivot) then 1 else 0
    else base (owner x)
  have stillModel (flipped : Bool) : Model edge rows occurrence target (vary flipped) := by
    constructor
    · intro a b step starts
      obtain ⟨sameOwner, increases⟩ := edgeLocal a b step
      by_cases inside : owner a = owner pivot
      · have both : owner b = owner pivot := sameOwner.symm.trans inside
        have initially : rank pivot < rank a ∨ (flipped = true ∧ a = pivot) := by
          by_contra inactive
          simp [vary, inside, inactive] at starts
        have later : rank pivot < rank b := by
          rcases initially with high | ⟨_, rfl⟩
          · exact high.trans increases
          · exact increases
        simp [vary, both, later]
      · have both : owner b ≠ owner pivot := by rwa [← sameOwner]
        have prior : base (owner a) = 1 := by simpa only [vary, ite_eq_right inside] using starts
        have next : vary flipped b = base (owner b) := by simp only [vary, ite_eq_right both]
        rwa [next, ← sameOwner]
    · intro c hc
      have away : ∃ i, owner (occurrence c i) ≠ owner pivot := by
        by_cases first : owner (occurrence c 0) = owner pivot
        · exact ⟨1, fun other => (alts c hc) (first.trans other.symm)⟩
        · exact ⟨0, first⟩
      obtain ⟨i, away⟩ := away
      exact ⟨i, by simpa [vary, away] using seeds c hc i⟩
  refine ⟨vary false, stillModel false, vary true, stillModel true, ?_⟩
  funext x
  change vary true x - vary false x = (Pi.single pivot 1 : A → F₂) x
  by_cases same : x = pivot
  · subst x
    simp [vary]
  · simp [vary, same]

end ImplicationAffineHull

#print axioms ImplicationAffineHull.strong_component_iff_equal
#print axioms ImplicationAffineHull.implication_hull_is_component_space
#print axioms ImplicationAffineHull.separated_dag_full_hull
