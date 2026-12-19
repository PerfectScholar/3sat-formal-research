import ResidualComplementaryTriple
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sublists

/-! Each sign of a private variable has at most one free occurrence after the complementary pair. -/
namespace CanonicalResidual.ComplementaryTriple.Boundary

open Cslib.Logic.PL

abbrev Piece := Clause Nat × Clause Nat

def slots (xs : List Piece) : Clause Nat := xs.flatMap Prod.fst

def outside (xs : List Piece) : Clause Nat := xs.flatMap Prod.snd

structure Good (xs : List Piece) : Prop where
  unique : (slots xs).Nodup
  bounded : ∀ r ∈ xs, ∀ l ∈ r.1, l.1 < 3
  nonempty : ∀ r ∈ xs, 0 < r.1.length
  width : ∀ r ∈ xs, r.1.length + r.2.length ≤ 3

def holds (s : Phase) (r : Piece) : Bool := r.1.any (fun l => atPhase s l.1 == l.2)

def feasible (xs : List Piece) : Bool := phases.any (fun s => xs.all (holds s))

theorem feasible_exact {xs : List Piece} : feasible xs = true ↔ ∃ s ∈ phases, ∀ r ∈ xs, holds s r = true := by
  simp only [feasible,List.any_eq_true,List.all_eq_true]

def isUnit (r : Piece) : Bool := decide (r.1.length = 1)

def units (xs : List Piece) : List Piece := xs.filter isUnit

def unitLits (xs : List Piece) : Clause Nat := slots (units xs)

theorem unit_row {r : Piece} (unit : isUnit r = true) : ∃ l, r.1 = [l] := by
  have one : r.1.length = 1 := of_decide_eq_true unit
  cases h : r.1 with
  | nil => simp [h] at one
  | cons a as =>
    have empty : as = [] := by simpa [h] using one
    exact ⟨a,by simp [empty]⟩

theorem mem_units {xs : List Piece} {r : Piece} : r ∈ units xs ↔ r ∈ xs ∧ isUnit r = true := List.mem_filter

theorem mem_unitLits {xs : List Piece} {l : Literal Nat} :
    l ∈ unitLits xs ↔ ∃ r ∈ xs, r.1 = [l] := by
  constructor
  · intro h
    obtain ⟨r,found,inRow⟩ := List.mem_flatMap.mp h
    obtain ⟨inSource,unit⟩ := mem_units.mp found
    obtain ⟨m,one⟩ := unit_row unit
    have eq : l = m := by simpa [one] using inRow
    exact ⟨r,inSource,by rw [eq]; exact one⟩
  · rintro ⟨r,found,one⟩
    exact List.mem_flatMap.mpr ⟨r,mem_units.mpr ⟨found,by simp [isUnit,one]⟩,by simp [one]⟩

theorem Good.restrict {xs ys : List Piece} (good : Good xs) (small : ys.Sublist xs) : Good ys :=
  ⟨(small.flatMap Prod.fst).nodup good.unique,fun r h l q => good.bounded r (small.subset h) l q,
    fun r h => good.nonempty r (small.subset h),fun r h => good.width r (small.subset h)⟩

theorem Good.rows_unique {xs : List Piece} (good : Good xs) : xs.Nodup := by
  have disjoint := (List.nodup_flatMap.mp good.unique).2
  have allowed (a b : Piece) (both : List.Disjoint a.1 b.1) (seen : a ∈ xs) : a ≠ b := by
    rintro rfl
    obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil a.1 (fun nil => by have h := good.nonempty a seen; simp [nil] at h)
    exact List.disjoint_left.mp both used used
  exact disjoint.imp_of_mem (fun {a b} ha _ h => allowed a b h ha)

private def alphabet : Clause Nat := [(0,false),(0,true),(1,false),(1,true),(2,false),(2,true)]

private theorem in_alphabet (l : Literal Nat) (bound : l.1 < 3) : l ∈ alphabet := by
  obtain ⟨v,b⟩ := l
  change v < 3 at bound
  have eq : v = 0 ∨ v = 1 ∨ v = 2 := by omega
  rcases eq with rfl | rfl | rfl <;> cases b <;> decide

theorem Good.slot_budget {xs : List Piece} (good : Good xs) : (slots xs).length ≤ 6 := by
  have touches : slots xs ⊆ alphabet := by
    intro l seen
    obtain ⟨r,used,inside⟩ := List.mem_flatMap.mp seen
    exact in_alphabet l (good.bounded r used l inside)
  exact good.unique.length_le_of_subset touches

theorem slots_ge_rows {xs : List Piece} (good : Good xs) : xs.length ≤ (slots xs).length := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    have size := good.nonempty r (by simp)
    have tail := ih (good.restrict (List.sublist_cons_self ..))
    simp only [slots,List.flatMap_cons,List.length_append,List.length_cons] at tail ⊢
    omega

theorem Good.rows_budget {xs : List Piece} (good : Good xs) : xs.length ≤ 6 :=
  (slots_ge_rows good).trans good.slot_budget

theorem unitLits_length (xs : List Piece) : (unitLits xs).length = (units xs).length := by
  have single (ys : List Piece) (all : ∀ r ∈ ys, isUnit r = true) : (slots ys).length = ys.length := by
    induction ys with
    | nil => rfl
    | cons r ys ih =>
      have one : r.1.length = 1 := of_decide_eq_true (all r (by simp))
      have tail := ih (fun p hp => all p (List.mem_cons_of_mem _ hp))
      simp only [slots,List.flatMap_cons,List.length_append,List.length_cons] at tail ⊢
      omega
  exact single _ (fun _ h => (mem_units.mp h).2)

theorem unitLits_unique {xs : List Piece} (good : Good xs) : (unitLits xs).Nodup :=
  (good.restrict (List.filter_sublist ..)).unique

theorem units_only_weight (xs : List Piece) (all : ∀ r ∈ xs, r.2.length ≤ 2) : (outside xs).length ≤ 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have tail := ih (fun r used => all r (List.mem_cons_of_mem _ used))
    have row := all p (by simp)
    simp only [outside,List.flatMap_cons,List.length_append,List.length_cons] at tail ⊢
    omega

theorem unit_weight {xs ys : List Piece} (good : Good xs) (small : ys ⊆ units xs) : (outside ys).length ≤ 2 * ys.length := by
  apply units_only_weight
  intro r used
  obtain ⟨source,one⟩ := mem_units.mp (small used)
  have size := good.width r source
  have inner : r.1.length = 1 := of_decide_eq_true one
  omega

theorem total_weight {xs : List Piece} (good : Good xs) :
    (outside xs).length ≤ xs.length + (units xs).length ∧ 2 * xs.length ≤ (slots xs).length + (units xs).length := by
  induction xs with
  | nil => simp [outside,units,slots]
  | cons r xs ih =>
    have ⟨out,ins⟩ := ih (good.restrict (List.sublist_cons_self ..))
    have width := good.width r List.mem_cons_self
    have nonempty := good.nonempty r List.mem_cons_self
    simp only [outside,slots,List.flatMap_cons,List.length_append] at out ins ⊢
    by_cases unit : isUnit r = true
    · have h : r.1.length = 1 := of_decide_eq_true unit
      simp [units,unit] at out ins ⊢
      omega
    · have h : r.1.length ≠ 1 := by simpa [isUnit] using unit
      simp [units,unit] at out ins ⊢
      omega

theorem small_units_width {xs : List Piece} (good : Good xs) (small : (units xs).length ≤ 2) :
    (outside xs).length ≤ 6 := by
  have ⟨out,inside⟩ := total_weight good
  have budget := good.slot_budget
  omega

theorem unit_holds {r : Piece} {l : Literal Nat} (single : r.1 = [l]) {s : Phase} :
    holds s r = true ↔ atPhase s l.1 = l.2 := by
  simp [holds,single]

end CanonicalResidual.ComplementaryTriple.Boundary

#print axioms CanonicalResidual.ComplementaryTriple.Boundary.Good.rows_budget
#print axioms CanonicalResidual.ComplementaryTriple.Boundary.small_units_width
