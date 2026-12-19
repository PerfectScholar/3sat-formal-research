import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitEnergy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit

namespace OneSidedObjective

open scoped BigOperators

set_option maxHeartbeats 2000000

def spinField (vs : Finset Nat) (coefficient : Nat → Int) (s : Nat → Int) : Int :=
  ∑ v ∈ vs, coefficient v*s v

def radius (vs : Finset Nat) (coefficient : Nat → Int) : Int := ∑ v ∈ vs, |coefficient v|

def localEnergy (diag pair : Int) (vs : Finset Nat) (coeff : Nat → Int) (x y : Int) (s : Nat → Int) : Int :=
  diag*x^2+pair*x*y+x*spinField vs coeff s

def LocalSafe (diag pair : Int) (vs : Finset Nat) (coeff : Nat → Int) : Prop :=
  ∀ s : Nat → Int, Ternary s → ∀ a b : Int,
    (a = -1 ∨ a = 0 ∨ a = 1) → (b = -1 ∨ b = 0 ∨ b = 1) →
    localEnergy diag pair vs coeff b b s ≤ localEnergy diag pair vs coeff a b s

theorem field_radius_nonnegative (vs : Finset Nat) (coeff : Nat → Int) : 0 ≤ radius vs coeff :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem field_bounds (vs : Finset Nat) (coeff : Nat → Int) {s : Nat → Int} (valid : Ternary s) :
    -radius vs coeff ≤ spinField vs coeff s ∧ spinField vs coeff s ≤ radius vs coeff := by
  have bound (v : Nat) : -|coeff v| ≤ coeff v*s v ∧ coeff v*s v ≤ |coeff v| := by
    have a := le_abs_self (coeff v)
    have b := neg_abs_le (coeff v)
    rcases valid v with h | h | h <;> rw [h] <;> constructor <;> omega
  constructor
  · unfold radius spinField
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun v _ => (bound v).1)
  · exact Finset.sum_le_sum (fun v _ => (bound v).2)

def maximizing (coeff : Nat → Int) (v : Nat) : Int := if 0 ≤ coeff v then 1 else -1

theorem maximizing_ternary (coeff : Nat → Int) : Ternary (maximizing coeff) := by
  intro v
  unfold maximizing
  split <;> simp

theorem field_attains_radius (vs : Finset Nat) (coeff : Nat → Int) :
    spinField vs coeff (maximizing coeff) = radius vs coeff := by
  unfold spinField radius
  apply Finset.sum_congr rfl
  intro v _
  by_cases sign : 0 ≤ coeff v
  · simp [maximizing,sign,abs_of_nonneg sign]
  · simp [maximizing,sign,abs_of_neg (lt_of_not_ge sign)]

theorem local_energy_delta (diag pair : Int) (vs : Finset Nat) (coeff : Nat → Int)
    (a b : Int) (s : Nat → Int) :
    localEnergy diag pair vs coeff b b s-localEnergy diag pair vs coeff a b s =
      diag*(b^2-a^2)+pair*(b-a)*b+(b-a)*spinField vs coeff s := by
  unfold localEnergy
  ring

theorem local_safe_iff (diag pair : Int) (vs : Finset Nat) (coeff : Nat → Int) :
    LocalSafe diag pair vs coeff ↔ radius vs coeff ≤ diag ∧ pair+diag+radius vs coeff ≤ 0 := by
  constructor
  · intro safe
    have valid := maximizing_ternary coeff
    have one := safe (maximizing coeff) valid (-1) 0 (by simp) (by simp)
    have two := safe (maximizing coeff) valid 0 1 (by simp) (by simp)
    simp only [localEnergy,field_attains_radius] at one two
    norm_num at one two
    exact ⟨by omega,by omega⟩
  · rintro ⟨low,high⟩ s hs a b ha hb
    have limits := field_bounds vs coeff hs
    have nonnegative := field_radius_nonnegative vs coeff
    have delta := local_energy_delta diag pair vs coeff a b s
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
      norm_num at delta <;> omega

theorem local_safe_obstruction (diag pair : Int) (vs : Finset Nat) (coeff : Nat → Int)
    (fails : diag < radius vs coeff ∨ 0 < pair+diag+radius vs coeff) :
    ∃ s : Nat → Int, Ternary s ∧ ∃ a b : Int,
      (a = -1 ∨ a = 0 ∨ a = 1) ∧ (b = -1 ∨ b = 0 ∨ b = 1) ∧
      localEnergy diag pair vs coeff a b s < localEnergy diag pair vs coeff b b s := by
  refine ⟨maximizing coeff,maximizing_ternary coeff,?_⟩
  rcases fails with low | high
  · refine ⟨-1,0,by simp,by simp,?_⟩
    simp only [localEnergy,field_attains_radius]
    norm_num
    omega
  · refine ⟨0,1,by simp,by simp,?_⟩
    simp only [localEnergy,field_attains_radius]
    norm_num
    omega

#print axioms field_bounds
#print axioms local_safe_iff
#print axioms local_safe_obstruction

end OneSidedObjective
end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit
