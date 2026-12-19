import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitManyArmBoundary

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

open OneSidedObjective
open scoped BigOperators

set_option maxHeartbeats 2600000

variable {α : Type} [Fintype α] [DecidableEq α]

def orientation (w : α → Int) (i : α) : Int := if w i < 0 then -1 else 1

def flipSpin (w s : α → Int) : α → Int := fun i => orientation w i*s i

def flipMatrix (w : α → Int) (q : α → α → Int) : α → α → Int :=
  fun i j => q i j*orientation w i*orientation w j

omit [Fintype α] [DecidableEq α] in
theorem flip_valid (w s : α → Int) (valid : ∀ i, SpinValue (s i)) :
    ∀ i, SpinValue (flipSpin w s i) := by
  intro i
  apply sign_value _ (valid i)
  unfold orientation
  split <;> simp [ValidSign]

omit [DecidableEq α] in
theorem flipped_field (w s : α → Int) :
    field w (flipSpin w s) = field (fun i => |w i|) s := by
  unfold field
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w i < 0
  · have nonpos : w i ≤ 0 := by omega
    simp [flipSpin,orientation,h,abs_of_nonpos nonpos]
  · have nonneg : 0 ≤ w i := by omega
    simp [flipSpin,orientation,h,abs_of_nonneg nonneg]

omit [DecidableEq α] in
theorem flipped_magnitude_field (w s : α → Int) :
    field (fun i => |w i|) (flipSpin w s) = field w s := by
  unfold field
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : w i < 0
  · have nonpos : w i ≤ 0 := by omega
    simp [flipSpin,orientation,h,abs_of_nonpos nonpos]
  · have nonneg : 0 ≤ w i := by omega
    simp [flipSpin,orientation,h,abs_of_nonneg nonneg]

omit [DecidableEq α] in
theorem flipped_bilinear (w : α → Int) (q : α → α → Int) (s : α → Int) :
    bilinear q (flipSpin w s) (flipSpin w s) = bilinear (flipMatrix w q) s s := by
  unfold bilinear
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold flipSpin flipMatrix
  ring

omit [DecidableEq α] in
theorem quadratic_gauge (a scale : Int) (w : α → Int) :
    QuadraticAtScale a w scale ↔ QuadraticAtScale a (fun i => |w i|) scale := by
  constructor
  · rintro ⟨k,q,eq⟩
    refine ⟨k,flipMatrix w q,?_⟩
    intro s valid
    have e := eq (flipSpin w s) (flip_valid w s valid)
    simpa only [boundary,flipped_field,flipped_bilinear] using e
  · rintro ⟨k,q,eq⟩
    refine ⟨k,flipMatrix w q,?_⟩
    intro s valid
    have e := eq (flipSpin w s) (flip_valid w s valid)
    simpa only [boundary,flipped_magnitude_field,flipped_bilinear] using e

theorem signed_finite_star_exact {a : Int} {w : α → Int} (nonzero : ∀ i, w i ≠ 0) {u v z : α}
    (largest : ∀ i, |w i| ≤ |w u|) (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    (∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale a w scale) ↔
      total (fun i => |w i|) ≤ a ∨
        (outsideTotal (fun i => |w i|) u ≤ a ∧ a+outsideTotal (fun i => |w i|) u ≤ |w u|) := by
  have rewrite : (∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale a w scale) ↔
      ∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale a (fun i => |w i|) scale := by
    constructor
    · rintro ⟨scale,nz,rep⟩
      exact ⟨scale,nz,(quadratic_gauge a scale w).mp rep⟩
    · rintro ⟨scale,nz,rep⟩
      exact ⟨scale,nz,(quadratic_gauge a scale w).mpr rep⟩
  rw [rewrite]
  exact finite_star_exact (fun i => abs_pos.mpr (nonzero i)) largest uv uz vz

#print axioms quadratic_gauge
#print axioms signed_finite_star_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

