import AffineUnionProjection
import AffineProjectionBlowup

/-! A flat cover can avoid the earlier CNF blowup, and a different linear-size
    CNF forces an exponential flat cover. -/

namespace AffineUnionBounds

open AffinePivotDefect AffineUnionProjection AffineProjectionBlowup Module

variable {V : Type} [AddCommGroup V] [Module F₂ V]

private theorem opposite {a b : F₂} : a ≠ b ↔ a = b + 1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;> decide

theorem complement_clause [FiniteDimensional F₂ V] (p : Flat V) :
    ∃ clause : List ((V →ₗ[F₂] F₂) × F₂), ∀ x,
      (∃ lit ∈ clause, lit.1 x = lit.2) ↔ ¬ p.Has x := by
  classical
  let annihilator : Submodule F₂ (V →ₗ[F₂] F₂) := p.direction.dualAnnihilator
  let _ := Module.Free.of_divisionRing F₂ (↥annihilator)
  let basis := Module.finBasis F₂ annihilator
  let lit := fun i => ((basis i).val, (basis i).val p.center + 1)
  have reads (x : V) :
      p.Has x ↔ ∀ i, (basis i).val x = (basis i).val p.center := by
    have dualReads : p.Has x ↔ ∀ f ∈ p.direction.dualAnnihilator, f (x - p.center) = 0 := by
      change x - p.center ∈ p.direction ↔ _
      conv_lhs => rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := p.direction),
        Submodule.mem_dualCoannihilator]
    rw [dualReads]
    constructor
    · intro vanishes i
      have h := vanishes (basis i).val (basis i).property
      rw [map_sub] at h
      exact sub_eq_zero.mp h
    · intro equations f hf
      let evaluation := (Module.Dual.eval F₂ V (x - p.center)).comp p.direction.dualAnnihilator.subtype
      have zero : evaluation = 0 := by
        apply basis.ext
        intro i
        change (basis i).val (x - p.center) = 0
        rw [map_sub, equations i, sub_self]
      exact LinearMap.congr_fun zero ⟨f, hf⟩
  refine ⟨List.ofFn lit, fun x => ?_⟩
  rw [reads]
  push Not
  constructor
  · rintro ⟨l, member, equation⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨i, opposite.mpr equation⟩
  · rintro ⟨i, outside⟩
    exact ⟨lit i, List.mem_ofFn.mpr ⟨i, rfl⟩, opposite.mp outside⟩

theorem triangle_cover_lower {n : ℕ} (pieces : List (Flat (Word n)))
    (fits : ∀ x, Covers pieces x ↔ ¬Goal x) :
    3 ^ n ≤ pieces.length * 2 ^ n := by
  classical
  have each := fun p : Flat (Word n) => complement_clause p
  choose clause clauseExact using each
  let cnf := pieces.map clause
  have exact (x : Word n) : Holds cnf x ↔ Goal x := by
    constructor
    · intro holds
      by_contra absent
      obtain ⟨p, member, inside⟩ := (fits x).mpr absent
      exact ((clauseExact p x).mp (holds _ (List.mem_map.mpr ⟨p, member, rfl⟩))) inside
    · intro goal c member
      obtain ⟨p, inside, rfl⟩ := List.mem_map.mp member
      exact (clauseExact p x).mpr (fun has => (fits x).mp ⟨p, inside, has⟩ goal)
  simpa only [cnf, List.length_map] using clauses_times_cube_bound cnf exact

def hitFlat {n : ℕ} (i : Fin n) : Flat (Word n) :=
  ⟨fun j => if j = i then both else 0, LinearMap.ker (LinearMap.proj i)⟩

theorem hitFlat_exact {n : ℕ} (i : Fin n) (x : Word n) :
    (hitFlat i).Has x ↔ x i = both := by
  change (x - (fun j => if j = i then both else 0)) ∈
    LinearMap.ker (LinearMap.proj (R := F₂) i) ↔ _
  rw [LinearMap.mem_ker]
  change x i - (if i = i then both else 0) = 0 ↔ _
  rw [ite_eq_left rfl, sub_eq_zero]

theorem goal_cover_size (n : ℕ) :
    ∃ pieces : List (Flat (Word n)), pieces.length = n ∧ ∀ x, Covers pieces x ↔ Goal x := by
  refine ⟨List.ofFn hitFlat, List.length_ofFn, fun x => ?_⟩
  constructor
  · rintro ⟨p, member, holds⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact ⟨i, (hitFlat_exact i x).mp holds⟩
  · rintro ⟨i, hits⟩
    exact ⟨hitFlat i, List.mem_ofFn.mpr ⟨i, rfl⟩, (hitFlat_exact i x).mpr hits⟩

private theorem separating_row (p : Flat V) (misses : ¬p.Has 0) :
    ∃ f : V →ₗ[F₂] F₂, ∀ x, p.Has x → f x = 1 := by
  classical
  have outside : p.center ∉ p.direction := by
    intro inside
    exact misses (by simpa only [Flat.Has, zero_sub] using p.direction.neg_mem inside)
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := p.direction),
    Submodule.mem_dualCoannihilator] at outside
  push Not at outside
  obtain ⟨f, member, nonzero⟩ := outside
  refine ⟨f, fun x hx => ?_⟩
  have kills := ((Submodule.mem_dualAnnihilator (W := p.direction) f).mp member) (x - p.center) hx
  rw [map_sub] at kills
  exact (sub_eq_zero.mp kills).trans ((bit_cases _).resolve_left nonzero)

theorem punctured_cover_bound [FiniteDimensional F₂ V] (pieces : List (Flat V))
    (fits : ∀ x, Covers pieces x ↔ x ≠ 0) :
    finrank F₂ V ≤ pieces.length := by
  classical
  have each (i : Fin pieces.length) :
      ∃ row : V →ₗ[F₂] F₂, ∀ x, (pieces.get i).Has x → row x = 1 := by
    apply separating_row
    exact fun hits => ((fits 0).mp ⟨_, List.get_mem pieces i, hits⟩) rfl
  choose row readings using each
  let evaluate := LinearMap.pi row
  have zero : LinearMap.ker evaluate = ⊥ := by
    apply le_antisymm _ bot_le
    intro x hx
    apply (Submodule.mem_bot (R := F₂)).mpr
    by_contra nonzero
    obtain ⟨p, hp, has⟩ := (fits x).mpr nonzero
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hp
    let j : Fin pieces.length := ⟨i, hi⟩
    have hit : (pieces.get j).Has x := by
      have same : pieces.get j = p := eq
      rwa [same]
    have atOne := readings j x hit
    have killed := congrFun (LinearMap.mem_ker.mp hx) j
    change row j x = 0 at killed
    exact zero_ne_one (killed.symm.trans atOne)
  have bound := evaluate.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp zero)
  simpa using bound

def shiftFlat (p : Flat V) (base : V) : Flat V :=
  ⟨p.center - base, p.direction⟩

theorem shiftFlat_exact (p : Flat V) (base x : V) :
    (shiftFlat p base).Has x ↔ p.Has (base + x) := by
  change x - (p.center - base) ∈ p.direction ↔ base + x - p.center ∈ p.direction
  rw [show x - (p.center - base) = base + x - p.center by abel]

def sliceLinear (n : ℕ) : (Fin n → F₂) →ₗ[F₂] Word n where
  toFun := fun x i => (0, x i)
  map_add' := by intros; ext i <;> simp
  map_smul' := by intros; ext i <;> simp

def sliceBase (n : ℕ) : Word n := fun _ => (1, 0)

theorem goal_cover_lower {n : ℕ} (pieces : List (Flat (Word n)))
    (fits : ∀ x, Covers pieces x ↔ Goal x) : n ≤ pieces.length := by
  classical
  let sliced := pieces.filterMap (fun p => (shiftFlat p (sliceBase n)).pull (sliceLinear n))
  have projected (x : Fin n → F₂) : Covers sliced x ↔ Covers pieces (sliceBase n + sliceLinear n x) := by
    constructor
    · rintro ⟨q, hq, inside⟩
      obtain ⟨p, hp, eq⟩ := List.mem_filterMap.mp hq
      exact ⟨p, hp, (shiftFlat_exact p _ _).mp ((Flat.pull_exact (sliceLinear n)
        (shiftFlat p (sliceBase n)) x).mp ⟨q, eq, inside⟩)⟩
    · rintro ⟨p, hp, inside⟩
      obtain ⟨q, eq, hq⟩ := (Flat.pull_exact (sliceLinear n)
        (shiftFlat p (sliceBase n)) x).mpr ((shiftFlat_exact p _ _).mpr inside)
      exact ⟨q, List.mem_filterMap.mpr ⟨p, hp, eq⟩, hq⟩
  have exact (x : Fin n → F₂) : Covers sliced x ↔ x ≠ 0 := by
    rw [projected, fits]
    have equivalence : Goal (sliceBase n + sliceLinear n x) ↔ ∃ i, x i = 1 := by
      simp [Goal, sliceBase, sliceLinear, both]
    rw [equivalence]
    constructor
    · rintro ⟨i, hi⟩ same
      rw [same] at hi
      exact zero_ne_one hi
    · intro nonzero
      by_contra! none
      exact nonzero (funext (fun i => (bit_cases (x i)).resolve_right (none i)))
  have lower := punctured_cover_bound sliced exact
  have size : sliced.length ≤ pieces.length := List.length_filterMap_le _ _
  exact (by simpa using lower : n ≤ sliced.length).trans size

end AffineUnionBounds

#print axioms AffineUnionBounds.complement_clause
#print axioms AffineUnionBounds.triangle_cover_lower
#print axioms AffineUnionBounds.goal_cover_size
#print axioms AffineUnionBounds.goal_cover_lower
