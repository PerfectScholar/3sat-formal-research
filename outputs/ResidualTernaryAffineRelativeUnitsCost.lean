import ResidualTernaryAffineRelativeUnits

/-! Count solver calls at the two short-circuit scans and at the final shared solve. -/
namespace CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits

open Cslib.Logic.PL Cslib.Complexity

private def findCount {α : Type} (test : α → Bool) : List α → Option α × Nat
  | [] => (none,0)
  | x :: xs =>
    if test x then (some x,1) else
      let rest := findCount test xs
      (rest.1,rest.2 + 1)

private theorem findCount_spec {α : Type} (test : α → Bool) (xs : List α) :
    (findCount test xs).1 = xs.find? test ∧ (findCount test xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    cases h : test x <;> simp [findCount,h,ih.1,ih.2]

private def allCount {α : Type} (test : α → Bool) : List α → Bool × Nat
  | [] => (true,0)
  | x :: xs =>
    if test x then
      let rest := allCount test xs
      (rest.1,rest.2 + 1)
    else (false,1)

private theorem allCount_spec {α : Type} (test : α → Bool) (xs : List α) :
    (allCount test xs).1 = xs.all test ∧ (allCount test xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons x xs ih =>
    cases h : test x <;> simp [allCount,List.all_cons,h,ih.1,ih.2]

def summarizeCount (g : Equations) (r : Clause Nat) : Equations × Nat :=
  let initial := findCount (live g) r
  match initial.1 with
  | none => ([impossible],initial.2)
  | some l =>
    let check := allCount (excludes g l) r
    (if check.1 then [PhaseJoin.AffineClauseLearning.pin l] else [],initial.2 + check.2)

theorem summarizeCount_spec (g : Equations) (r : Clause Nat) :
    (summarizeCount g r).1 = summarize g r ∧ (summarizeCount g r).2 ≤ 2*r.length := by
  obtain ⟨result,bound⟩ := findCount_spec (live g) r
  unfold summarizeCount summarize
  dsimp only
  rw [result]
  cases h : r.find? (live g) with
  | none =>
    refine ⟨rfl,?_⟩
    change (findCount (live g) r).2 ≤ 2*r.length
    omega
  | some l =>
    obtain ⟨checked,rem⟩ := allCount_spec (excludes g l) r
    constructor
    · change (if (allCount (excludes g l) r).1 then [PhaseJoin.AffineClauseLearning.pin l] else []) =
        (if r.all (excludes g l) then [PhaseJoin.AffineClauseLearning.pin l] else [])
      rw [checked]
    · change (findCount (live g) r).2 + (allCount (excludes g l) r).2 ≤ 2*r.length
      omega

private def unitsCount (g : Equations) : Form → Equations × Nat
  | [] => ([],0)
  | r :: rest =>
    let first := summarizeCount g r
    let next := unitsCount g rest
    (first.1 ++ next.1, first.2+next.2)

private theorem unitsCount_spec (g : Equations) (f : Form) :
    (unitsCount g f).1 = units g f ∧ (unitsCount g f).2 ≤ 2*(f.flatMap id).length := by
  induction f with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons r f ih =>
    obtain ⟨same,one⟩ := summarizeCount_spec g r
    simp only [unitsCount,units,List.flatMap_cons,List.length_append,id_eq] at *
    exact ⟨by rw [same,ih.1], by have later := ih.2; omega⟩

def mergedCount (f : Form) (g : Equations) : Bool × Nat :=
  let learned := unitsCount g f
  (!XORSAT.solve (learned.1 ++ g),learned.2 + 1)

theorem mergedCount_spec (f : Form) (g : Equations) :
    (mergedCount f g).1 = merged f g ∧ (mergedCount f g).2 ≤ queryBudget f := by
  obtain ⟨same,bound⟩ := unitsCount_spec g f
  exact ⟨by simp [mergedCount,merged,same], by simpa [mergedCount,queryBudget] using Nat.succ_le_succ bound⟩

theorem mergedCount_width_three {f : Form} (g : Equations) (width : ∀ r ∈ f, r.length ≤ 3) :
    (mergedCount f g).2 ≤ 6*f.length+1 := (mergedCount_spec f g).2.trans (queryBudget_width_three width)

end CanonicalResidual.TernaryMixedRelation.Auxiliary.Pair.Shared.Elimination.Boundary.SharedGuard.Learning.AffineExchange.PatternCover.RelativeUnits
