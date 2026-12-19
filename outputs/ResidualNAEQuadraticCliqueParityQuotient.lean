import ResidualNAEQuadraticCliqueTwoClasses

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient

set_option maxHeartbeats 3800000

/-- The nearest integer of the same parity obtained by reducing magnitude
without changing a nonzero sign. -/
def trim (s : Int) : Int :=
  if s % 2 = 0 then 0 else if s < 0 then -1 else 1

theorem trim_sq (s : Int) : trim s ^ 2 ≤ s ^ 2 := by
  unfold trim
  split
  · simpa using sq_nonneg s
  · split
    all_goals
      have : 1 ≤ s ^ 2 := by
        rcases le_or_gt 0 s with h | h
        · have : 1 ≤ s := by omega
          nlinarith [Int.mul_nonneg (show 0 ≤ s - 1 by omega) (show 0 ≤ s + 1 by omega)]
        · nlinarith [Int.mul_nonneg (show 0 ≤ -s - 1 by omega) (show 0 ≤ -s + 1 by omega)]
      simpa using this

theorem trim_neg (s : Int) : trim (-s) = -trim s := by
  unfold trim
  by_cases even : s % 2 = 0
  · rw [ite_eq_left even,ite_eq_left (show (-s) % 2 = 0 by omega)]
    norm_num
  · rw [ite_eq_right even,ite_eq_right (show (-s) % 2 ≠ 0 by omega)]
    split <;> split <;> omega

theorem trim_add_sq (s t : Int) : (trim s + trim t)^2 ≤ (s + t)^2 := by
  have lower (x k : Int) (hk : 0 ≤ k) (hx : k ≤ x ∨ x ≤ -k) : k^2 ≤ x^2 := by
    rcases hx with h | h
    · nlinarith [Int.mul_nonneg (show 0 ≤ x - k by omega) (show 0 ≤ x + k by omega)]
    · nlinarith [Int.mul_nonneg (show 0 ≤ -x - k by omega) (show 0 ≤ -x + k by omega)]
  by_cases hs : s%2 = 0 <;> by_cases ht : t%2 = 0
  · simpa [trim,hs,ht] using sq_nonneg (s+t)
  · have l := lower (s+t) 1 (by decide) (by omega)
    by_cases ht' : t < 0 <;> simpa [trim,hs,ht,ht'] using l
  · have l := lower (s+t) 1 (by decide) (by omega)
    by_cases hs' : s < 0 <;> simpa [trim,hs,ht,hs'] using l
  · by_cases hs' : s < 0 <;> by_cases ht' : t < 0
    · have l := lower (s+t) 2 (by decide) (by omega)
      norm_num [trim,hs,ht,hs',ht'] at l ⊢
      exact l
    · simpa [trim,hs,ht,hs',ht'] using sq_nonneg (s+t)
    · simpa [trim,hs,ht,hs',ht'] using sq_nonneg (s+t)
    · have l := lower (s+t) 2 (by decide) (by omega)
      norm_num [trim,hs,ht,hs',ht'] at l ⊢
      exact l

def gap (s : Int) : Int := s^2 - (trim s)^2

theorem gap_nonneg (s : Int) : 0 ≤ gap s := sub_nonneg.mpr (trim_sq s)

theorem cross_bound (w s t : Int) :
    2*w*(trim s*trim t-s*t) ≤ (w.natAbs : Int)*(gap s+gap t) := by
  by_cases pos : 0 ≤ w
  · have h := mul_le_mul_of_nonneg_left (trim_add_sq s t) pos
    rw [Int.natAbs_of_nonneg pos]
    unfold gap
    nlinarith only [h]
  · have h := trim_add_sq s (-t)
    rw [trim_neg] at h
    have q := mul_le_mul_of_nonneg_left h (show 0 ≤ -w by omega)
    have abs : (w.natAbs : Int) = -w := by omega
    rw [abs]
    unfold gap
    nlinarith only [q]

section ListScore

variable {α : Type}

def incident (w : α → α → Int) (i : α) (xs : List α) : Int :=
  (xs.map fun j => (w i j).natAbs : List Int).sum

def diagonal (w : α → α → Int) (d : α → Int) : List α → Prop
  | [] => True
  | i :: xs => incident w i xs ≤ d i ∧
      diagonal w (fun j => d j - (w i j).natAbs) xs

def quadratic (w : α → α → Int) (d s : α → Int) : List α → Int
  | [] => 0
  | i :: xs => d i * (s i)^2 +
      (xs.map fun j => 2*w i j*s i*s j).sum + quadratic w d s xs

theorem diagonal_of_bounds (w : α → α → Int) (d : α → Int) (xs : List α)
    (symm : ∀ i j, w i j = w j i)
    (bounds : ∀ i ∈ xs, incident w i xs ≤ d i) : diagonal w d xs := by
  induction xs generalizing d with
  | nil => trivial
  | cons i xs ih =>
    refine ⟨?_,ih (fun j => d j - (w i j).natAbs) ?_⟩
    · have h := bounds i (by simp)
      simp only [incident,List.map_cons,List.sum_cons] at h ⊢
      omega
    · intro j seen
      have h := bounds j (List.mem_cons_of_mem i seen)
      simp only [incident,List.map_cons,List.sum_cons] at h ⊢
      rw [symm j i] at h
      omega

private theorem diagonal_shift (w : α → α → Int) (d a s : α → Int) (xs : List α) :
    quadratic w d s xs = quadratic w (fun j => d j - a j) s xs +
      (xs.map fun j => a j * (s j)^2).sum := by
  induction xs with
  | nil => simp [quadratic]
  | cons i xs ih =>
    simp only [quadratic,List.map_cons,List.sum_cons]
    linear_combination ih

private theorem spend_incident (w : α → α → Int) (s : α → Int) (i : α) (xs : List α) :
    (xs.map fun j => 2*w i j*trim (s i)*trim (s j)).sum +
      (xs.map fun j => (w i j).natAbs * (trim (s j))^2).sum ≤
    (xs.map fun j => 2*w i j*s i*s j).sum +
      (xs.map fun j => (w i j).natAbs * (s j)^2).sum +
      incident w i xs * gap (s i) := by
  induction xs with
  | nil => simp [incident]
  | cons j xs ih =>
    simp only [incident,List.map_cons,List.sum_cons,add_mul] at ih ⊢
    have h := cross_bound (w i j) (s i) (s j)
    unfold gap at *
    linarith only [ih,h]

/-- Diagonal dominance pays for clamping the integer sums of all classes
simultaneously, with either sign of cross interaction. -/
theorem quadratic_trim_le (w : α → α → Int) (d s : α → Int) (xs : List α)
    (dom : diagonal w d xs) : quadratic w d (trim ∘ s) xs ≤ quadratic w d s xs := by
  induction xs generalizing d with
  | nil => simp [quadratic]
  | cons i xs ih =>
    obtain ⟨head,tail⟩ := dom
    have inner := ih (fun j => d j - (w i j).natAbs) tail
    have spent := spend_incident w s i xs
    have width := mul_le_mul_of_nonneg_right head (gap_nonneg (s i))
    simp only [quadratic,Function.comp_apply]
    rw [diagonal_shift w d (fun j => (w i j).natAbs) (trim ∘ s) xs,
        diagonal_shift w d (fun j => (w i j).natAbs) s xs]
    simp only [Function.comp_apply]
    unfold gap at *
    linarith only [inner,spent,width]

end ListScore

#print axioms trim_add_sq
#print axioms cross_bound
#print axioms diagonal_of_bounds
#print axioms quadratic_trim_le

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.ParityQuotient
