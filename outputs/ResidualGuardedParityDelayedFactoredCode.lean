import ResidualGuardedParityDelayedFactoredCoupling

/-! A linear encoding with copies and a parity coordinate for every pair of source bits. -/
namespace CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

open Cofactor (Assignment)
open AffinePivotDefect (F₂)
open AffineProjectionBlowup (Word)
open AffineLower (bit bit_add bit_injective bit_decode)
open OrderLower (leftName rightName)

def width (n : Nat) : Nat := 2*n

def copyName {n : Nat} (i : Fin (width n)) : Nat := width n + i

def pairName {n : Nat} (i j : Fin (width n)) : Nat := 2*width n + (width n * i + j)

def labelBound (n : Nat) : Nat := 2*width n + (width n)^2

theorem origin_lt_bound {n i : Nat} (inside : i < width n) : i < labelBound n := by
  unfold labelBound
  omega

theorem copy_lt_bound {n : Nat} (i : Fin (width n)) : copyName i < labelBound n := by
  have inside := i.isLt
  unfold copyName labelBound
  omega

theorem pair_lt_bound {n : Nat} (i j : Fin (width n)) : pairName i j < labelBound n := by
  have inside := j.isLt
  have next := Nat.mul_le_mul_left (width n) (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ] at next
  unfold pairName labelBound
  rw [pow_two]
  omega

def coordinate (n v : Nat) : Word n →ₗ[F₂] F₂ :=
  if v < width n then AffineLower.read n v
  else if v < 2*width n then AffineLower.read n (v-width n)
  else
    let offset := v-2*width n
    AffineLower.read n (offset / width n) + AffineLower.read n (offset % width n)

theorem chart_origin {n i : Nat} (below : i < width n) (x : Word n) :
    chart (coordinate n) x i = AffineLower.assignment x i := by
  apply bit_injective
  rw [chart,bit_decode,coordinate,ite_eq_left below,AffineLower.read_exact]

theorem chart_copy {n : Nat} (i : Fin (width n)) (x : Word n) :
    chart (coordinate n) x (copyName i) = chart (coordinate n) x i := by
  have below := i.isLt
  have above : ¬ copyName i < width n := by unfold copyName; omega
  have inside : copyName i < 2*width n := by unfold copyName; omega
  have offset : copyName i - width n = i := by unfold copyName; omega
  apply bit_injective
  simp only [chart,bit_decode,coordinate,ite_eq_right above,ite_eq_left inside,offset,ite_eq_left below]

theorem chart_pair {n : Nat} (i j : Fin (width n)) (x : Word n) :
    chart (coordinate n) x (pairName i j) = chart (coordinate n) x i + chart (coordinate n) x j := by
  have mPos : 0 < width n := i.pos
  have above : ¬ pairName i j < width n := by unfold pairName; omega
  have beyond : ¬ pairName i j < 2*width n := by unfold pairName; omega
  have offset : pairName i j - 2*width n = width n * i + j := by unfold pairName; omega
  have quo : (width n * i + j) / width n = i := by
    rw [Nat.mul_add_div mPos,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  have rem : (width n * i + j) % width n = j := by
    rw [Nat.mul_add_mod,Nat.mod_eq_of_lt j.isLt]
  apply bit_injective
  simp only [chart,bit_add,bit_decode,coordinate,ite_eq_right above,ite_eq_right beyond,offset,quo,rem,
    ite_eq_left i.isLt,ite_eq_left j.isLt,LinearMap.add_apply]

def Target (n : Nat) (a : Assignment) : Prop :=
  (∀ i : Fin n, (a (leftName i) || a (rightName i)) = true) ∧
    (∀ i : Fin (width n), a (copyName i) = a i) ∧
    (∀ i j : Fin (width n), a (pairName i j) = a i + a j)

theorem origin_pair_bounds {n : Nat} (i : Fin n) :
    leftName i < width n ∧ rightName i < width n := by
  have below := i.isLt
  unfold width leftName rightName
  omega

private theorem decoded_injective {n : Nat} (x y : Word n)
    (agree : ∀ v ∈ List.range (width n), chart (coordinate n) x v = chart (coordinate n) y v) : x = y := by
  funext i
  obtain ⟨hi,hj⟩ := origin_pair_bounds i
  have left := agree (leftName i) (List.mem_range.mpr hi)
  have right := agree (rightName i) (List.mem_range.mpr hj)
  rw [chart_origin hi,chart_origin hi,AffineLower.assignment,AffineLower.assignment,
    OrderLower.word_left,OrderLower.word_left] at left
  rw [chart_origin hj,chart_origin hj,AffineLower.assignment,AffineLower.assignment,
    OrderLower.word_right,OrderLower.word_right] at right
  exact Prod.ext (by simpa only [bit_decode] using congrArg bit left)
    (by simpa only [bit_decode] using congrArg bit right)

def parityChart (n : Nat) : Chart n where
  coordinate := coordinate n
  origins := List.range (width n)
  target := Target n
  links := by
    constructor
    · intro v hv
      let i : Fin (width n) := ⟨v,List.mem_range.mp hv⟩
      have pos : 0 < width n := i.pos
      exact ⟨copyName i,by change width n + v ≠ v; omega,fun _ h => h.2.1 i⟩
    · intro v hv w hw
      let i : Fin (width n) := ⟨v,List.mem_range.mp hv⟩
      let j : Fin (width n) := ⟨w,List.mem_range.mp hw⟩
      exact ⟨pairName i j,fun _ h => h.2.2 i j⟩
  distinct := decoded_injective
  sound := by
    intro x a target agree i
    obtain ⟨hi,hj⟩ := origin_pair_bounds i
    have h := target.1 i
    rw [agree (leftName i) (List.mem_range.mpr hi),agree (rightName i) (List.mem_range.mpr hj),
      chart_origin hi,chart_origin hj] at h
    exact (AffineLower.points x i).mp h
  complete := by
    intro x holds
    refine ⟨?_,fun i => chart_copy i x,fun i j => chart_pair i j x⟩
    intro i
    obtain ⟨hi,hj⟩ := origin_pair_bounds i
    rw [chart_origin hi,chart_origin hj]
    exact (AffineLower.points x i).mpr (holds i)

theorem coupled_lower {n cap : Nat} (fs : List Body)
    (valid : ∀ body ∈ fs, Valid body)
    (bound : ∀ body ∈ fs, ∀ f ∈ body, f.2.length ≤ cap)
    (exactOn : ∀ a, (∃ body ∈ fs, Holds body a) ↔ Target n a) :
    3^n ≤ fs.length * max 1 cap * 2^n :=
  frontier_lower (parityChart n) fs valid bound exactOn

end CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling

#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.chart_pair
#print axioms CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Coupling.coupled_lower
