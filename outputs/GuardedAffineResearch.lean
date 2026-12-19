import Std

/-!
Two results about exact existential projection of Boolean formulas.

Build with Lean 4.19.0: `lean GuardedAffineResearch.lean`. No Mathlib dependency.

The affine theorem is applied on a slice with all but one data bit fixed.
The remaining bits are the k+1 switches and one data bit. Exactly one
point violates the guarded parity rule on each slice. At most k affine
guard tests and one conclusion are represented by their joint observation.

The selector encoding uses a separate triple of fresh Boolean variables
for each clause. The projection theorem preserves every original assignment.
-/

namespace Research

private def skipIndex {n : Nat} (p y : Fin (n + 1)) (hne : y ≠ p) : Fin n := by
  have distinct : y.val ≠ p.val := fun h => hne (Fin.ext h)
  have hy := y.isLt
  have hp := p.isLt
  refine ⟨if y.val < p.val then y.val else y.val - 1, ?_⟩
  split <;> omega

private theorem omit_injective {n : Nat} (p y z : Fin (n + 1))
    (hy : y ≠ p) (hz : z ≠ p) (h : skipIndex p y hy = skipIndex p z hz) : y = z := by
  apply Fin.ext
  have hy' : y.val ≠ p.val := fun he => hy (Fin.ext he)
  have hz' : z.val ≠ p.val := fun he => hz (Fin.ext he)
  have hv := congrArg Fin.val h
  change (if y.val < p.val then y.val else y.val - 1) =
      (if z.val < p.val then z.val else z.val - 1) at hv
  by_cases hyl : y.val < p.val <;> by_cases hzl : z.val < p.val <;>
    simp [hyl, hzl] at hv <;> omega

private theorem noInjectionFinSucc (n : Nat) (f : Fin (n + 1) → Fin n)
    (hf : ∀ ⦃x y⦄, f x = f y → x = y) : False := by
  induction n with
  | zero =>
    exact Fin.elim0 (f 0)
  | succ n ih =>
    let pivot := f (Fin.last (n + 1))
    have hAvoid (x : Fin (n + 1)) : f x.castSucc ≠ pivot := by
      intro h
      have hh : x.castSucc = Fin.last (n + 1) := hf h
      have hx := x.isLt
      have hval := congrArg Fin.val hh
      change x.val = n + 1 at hval
      omega
    apply ih (fun x => skipIndex pivot (f x.castSucc) (hAvoid x))
    intro x y h
    have he : x.castSucc = y.castSucc :=
      hf (omit_injective pivot (f x.castSucc) (f y.castSucc) (hAvoid x) (hAvoid y) h)
    exact Fin.ext (congrArg (@Fin.val (n + 2)) he)

theorem finCollision {a b : Nat} (f : Fin a → Fin b) (hsize : b < a) :
    ∃ x y, x ≠ y ∧ f x = f y := by
  classical
  by_cases hex : ∃ x y, x ≠ y ∧ f x = f y
  · exact hex
  · exfalso
    let liftIndex (i : Fin (b + 1)) : Fin a := ⟨i.val, by have := i.isLt; omega⟩
    apply noInjectionFinSucc b (fun x => f (liftIndex x))
    intro x y h
    by_cases he : x = y
    · exact he
    · exfalso
      refine hex ⟨liftIndex x, liftIndex y, ?_, h⟩
      intro hh
      exact he (Fin.ext (congrArg (@Fin.val a) hh))

/-- Coordinatewise affine maps over F₂ preserve ternary XOR. -/
def TernaryAffine {n m : Nat} (f : BitVec n → BitVec m) : Prop :=
  ∀ x y z, f ((x ^^^ y) ^^^ z) = (f x ^^^ f y) ^^^ f z

/-- Any sound rejection predicate on k+1 affine observations accepts all points
    if its permissible rejection set is a single point of a (k+2)-bit slice. -/
theorem noShortAffineRejection {k : Nat} (observe : BitVec (k + 2) → BitVec (k + 1))
    (affine : TernaryAffine observe) (bad : BitVec (k + 2))
    (rejects : BitVec (k + 1) → Prop)
    (sound : ∀ x, x ≠ bad → ¬ rejects (observe x)) :
    ∀ x, ¬ rejects (observe x) := by
  have larger : 2 ^ (k + 1) < 2 ^ (k + 2) := by
    have positive : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _
    change 2 ^ (k + 1) < 2 ^ ((k + 1) + 1)
    rw [Nat.pow_succ]
    omega
  let f (i : Fin (2 ^ (k + 2))) : Fin (2 ^ (k + 1)) := (observe ⟨i⟩).toFin
  obtain ⟨i, j, hne, heq⟩ := finCollision f larger
  let x : BitVec (k + 2) := ⟨i⟩
  let y : BitVec (k + 2) := ⟨j⟩
  have different : x ≠ y := fun h => hne (congrArg BitVec.toFin h)
  have obsEq : observe x = observe y :=
    congrArg (fun a : Fin (2 ^ (k + 1)) => (⟨a⟩ : BitVec (k + 1))) heq
  have other : (x ^^^ y) ^^^ bad ≠ bad := by
    intro h
    apply different
    apply BitVec.xor_eq_zero_iff.mp
    apply (BitVec.xor_left_inj bad).mp
    simpa only [BitVec.zero_xor] using h
  have obsAtOther : observe ((x ^^^ y) ^^^ bad) = observe bad := by
    rw [affine x y bad, obsEq]
    simp
  have atBad := sound ((x ^^^ y) ^^^ bad) other
  rw [obsAtOther] at atBad
  intro t
  by_cases ht : t = bad
  · subst t
    exact atBad
  · exact sound t ht

/-- Each check can exclude at most one indexed forbidden assignment. -/
theorem uniqueCoverageLowerBound {points checks : Nat}
    (excludes : Fin checks → Fin points → Prop)
    (cover : ∀ x, ∃ j, excludes j x)
    (unique : ∀ j x y, excludes j x → excludes j y → x = y) :
    points ≤ checks := by
  classical
  by_cases h : points ≤ checks
  · exact h
  · exfalso
    let selected (x : Fin points) : Fin checks := Classical.choose (cover x)
    obtain ⟨x, y, hne, heq⟩ := finCollision selected (by omega)
    have hx : excludes (selected x) x := Classical.choose_spec (cover x)
    have hy : excludes (selected y) y := Classical.choose_spec (cover y)
    rw [← heq] at hy
    exact hne (unique (selected x) x y hx hy)

/-- One 3-XOR and three single-guard implications. -/
def SelectorConstraints (a b c u v w : Bool) : Prop :=
  ((u ^^ v) ^^ w) = true ∧
  (u = true → a = true) ∧ (v = true → b = true) ∧ (w = true → c = true)

def select (a b c : Bool) : Bool × Bool × Bool :=
  (a, !a && b, !a && !b && c)

theorem selectCorrect (a b c : Bool) (h : a = true ∨ b = true ∨ c = true) :
    let s := select a b c
    SelectorConstraints a b c s.1 s.2.1 s.2.2 := by
  cases a <;> cases b <;> cases c <;> simp_all [select, SelectorConstraints]

theorem clauseProjection (a b c : Bool) :
    (∃ u v w : Bool, SelectorConstraints a b c u v w) ↔
      a = true ∨ b = true ∨ c = true := by
  constructor
  · rintro ⟨u, v, w, h⟩
    cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;>
      simp_all [SelectorConstraints]
  · intro h
    let s := select a b c
    exact ⟨s.1, s.2.1, s.2.2, selectCorrect a b c h⟩

/-- The pointwise equivalence holds simultaneously for a conjunction of clauses.
    The three Boolean functions on the left are the fresh selectors. -/
theorem formulaProjection {ClauseIndex : Type} (a b c : ClauseIndex → Bool) :
    (∃ u v w : ClauseIndex → Bool, ∀ i, SelectorConstraints (a i) (b i) (c i)
        (u i) (v i) (w i)) ↔
      (∀ i, a i = true ∨ b i = true ∨ c i = true) := by
  constructor
  · rintro ⟨u, v, w, h⟩ i
    exact (clauseProjection (a i) (b i) (c i)).mp ⟨u i, v i, w i, h i⟩
  · intro h
    let s (i : ClauseIndex) := select (a i) (b i) (c i)
    exact ⟨fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2,
      fun i => selectCorrect (a i) (b i) (c i) (h i)⟩

/-- A block summary interchangeable in every exterior context must retain
    the whole existential projection. The proof uses only point contexts. -/
theorem contextIffProjection {Boundary Local : Type}
    (block : Boundary → Local → Prop) (summary : Boundary → Prop) :
    (∀ context : Boundary → Prop,
      (∃ y x, block y x ∧ context y) ↔ (∃ y, summary y ∧ context y)) ↔
    (∀ y, (∃ x, block y x) ↔ summary y) := by
  constructor
  · intro allContexts y
    have point := allContexts (fun y' => y' = y)
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨y', hsum, hy⟩ := point.mp ⟨y, x, hx, rfl⟩
      exact hy ▸ hsum
    · intro hsum
      obtain ⟨y', x, hx, hy⟩ := point.mpr ⟨y, hsum, rfl⟩
      exact ⟨x, hy ▸ hx⟩
  · intro project context
    constructor
    · rintro ⟨y, x, hx, hc⟩
      exact ⟨y, (project y).mp ⟨x, hx⟩, hc⟩
    · rintro ⟨y, hs, hc⟩
      obtain ⟨x, hx⟩ := (project y).mpr hs
      exact ⟨y, x, hx, hc⟩

/-- A basis of guard observations suffices to freeze every guard in a slice. -/
theorem satisfiableIffSomeGuardPattern {Assignment Constraint : Type} {rank : Nat}
    (base : Assignment → Prop) (observe : Assignment → BitVec rank)
    (guard : Constraint → BitVec rank → Prop) (conclude : Constraint → Assignment → Prop) :
    (∃ x, base x ∧ ∀ i, guard i (observe x) → conclude i x) ↔
    (∃ pattern x, observe x = pattern ∧ base x ∧
      ∀ i, guard i pattern → conclude i x) := by
  constructor
  · rintro ⟨x, hb, h⟩
    exact ⟨observe x, x, rfl, hb, h⟩
  · rintro ⟨pattern, x, hp, hb, h⟩
    exact ⟨x, hb, fun i hg => h i (hp ▸ hg)⟩
/-- Truth table for the four 3-CNF clauses of an XOR gate. -/
theorem xorGateCNF (x y z : Bool) :
    ((x = true ∨ y = true ∨ z = false) ∧
      (x = true ∨ y = false ∨ z = true) ∧
      (x = false ∨ y = true ∨ z = true) ∧
      (x = false ∨ y = false ∨ z = false)) ↔ z = (x ^^ y) := by
  cases x <;> cases y <;> cases z <;> decide

/-- Truth table for the three clauses of an AND gate. -/
theorem andGateCNF (x y z : Bool) :
    ((x = false ∨ y = false ∨ z = true) ∧
      (z = false ∨ x = true) ∧
      (z = false ∨ y = true)) ↔ z = (x && y) := by
  cases x <;> cases y <;> cases z <;> decide
end Research

#print axioms Research.noShortAffineRejection
#print axioms Research.uniqueCoverageLowerBound
#print axioms Research.formulaProjection

#print axioms Research.contextIffProjection
#print axioms Research.satisfiableIffSomeGuardPattern

#print axioms Research.xorGateCNF
#print axioms Research.andGateCNF
