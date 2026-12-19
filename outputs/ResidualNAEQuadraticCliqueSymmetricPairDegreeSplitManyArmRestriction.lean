import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitThreeArmObjective

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

open OneSidedObjective ThreeArmObjective
open scoped BigOperators

set_option maxHeartbeats 3500000

variable {α : Type} [Fintype α] [DecidableEq α]

def spike (i : α) (x : Int) : α → Int := fun j => if j=i then x else 0

def addSpin (s t : α → Int) : α → Int := fun i => s i+t i

def field (w s : α → Int) : Int := ∑ i, w i*s i

def boundary (a : Int) (w s : α → Int) : Int := min 0 (a-|field w s|)

def bilinear (q : α → α → Int) (s t : α → Int) : Int := ∑ i, ∑ j, q i j*s i*t j

def QuadraticAtScale (a : Int) (w : α → Int) (scale : Int) : Prop :=
  ∃ k : Int, ∃ q : α → α → Int, ∀ s : α → Int, (∀ i, SpinValue (s i)) →
    scale*boundary a w s = k+bilinear q s s

omit [DecidableEq α] in
theorem field_add (w s t : α → Int) : field w (addSpin s t) = field w s+field w t := by
  simp [field,addSpin,mul_add,Finset.sum_add_distrib]

theorem field_spike (w : α → Int) (i : α) (x : Int) : field w (spike i x) = w i*x := by
  simp [field,spike,mul_ite]

omit [DecidableEq α] in
theorem bilinear_add_left (q : α → α → Int) (s t r : α → Int) :
    bilinear q (addSpin s t) r = bilinear q s r+bilinear q t r := by
  simp [bilinear,addSpin,mul_add,add_mul,Finset.sum_add_distrib]

omit [DecidableEq α] in
theorem bilinear_add_right (q : α → α → Int) (s t r : α → Int) :
    bilinear q s (addSpin t r) = bilinear q s t+bilinear q s r := by
  simp [bilinear,addSpin,mul_add,Finset.sum_add_distrib]

theorem bilinear_spike (q : α → α → Int) (i j : α) (x y : Int) :
    bilinear q (spike i x) (spike j y) = q i j*x*y := by
  simp [bilinear,spike,mul_ite,ite_mul]

omit [Fintype α] in
theorem spike_valid (i : α) {x : Int} (hx : SpinValue x) :
    ∀ j, SpinValue (spike i x j) := by
  intro j
  by_cases h : j=i
  · simpa [spike,h] using hx
  · simp [spike,h,SpinValue]

omit [Fintype α] in
theorem pair_valid {i j : α} (distinct : i ≠ j) {x y : Int} (hx : SpinValue x) (hy : SpinValue y) :
    ∀ k, SpinValue (addSpin (spike i x) (spike j y) k) := by
  intro k
  by_cases hi : k=i
  · subst k
    simpa [addSpin,spike,distinct] using hx
  · by_cases hj : k=j
    · subst k
      simpa [addSpin,spike,Ne.symm distinct] using hy
    · simp [addSpin,spike,hi,hj,SpinValue]

omit [Fintype α] in
theorem triple_valid {i j k : α} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {x y z : Int} (hx : SpinValue x) (hy : SpinValue y) (hz : SpinValue z) :
    ∀ t, SpinValue (addSpin (addSpin (spike i x) (spike j y)) (spike k z) t) := by
  intro t
  by_cases hi : t=i
  · subst t
    simpa [addSpin,spike,ij,ik] using hx
  · by_cases hj : t=j
    · subst t
      simpa [addSpin,spike,hi,jk] using hy
    · by_cases hk : t=k
      · subst t
        simpa [addSpin,spike,Ne.symm ik,Ne.symm jk] using hz
      · simp [addSpin,spike,hi,hj,hk,SpinValue]

theorem triple_restriction {a scale : Int} {w : α → Int}
    (rep : QuadraticAtScale a w scale) {i j k : α} (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ThreeArmObjective.QuadraticAtScale a (w i) (w j) (w k) scale := by
  obtain ⟨base,q,exactQ⟩ := rep
  refine ⟨base,q i i,q j j,q k k,q i j+q j i,q i k+q k i,q j k+q k j,?_⟩
  intro x y z hx hy hz
  have e := exactQ (addSpin (addSpin (spike i x) (spike j y)) (spike k z))
    (triple_valid ij ik jk hx hy hz)
  simp only [boundary,field_add,field_spike,bilinear_add_left,bilinear_add_right,bilinear_spike] at e
  unfold minimized tripleQuad
  linarith only [e]

theorem pivot_pair_bounds {a scale : Int} {w : α → Int} (nz : scale ≠ 0)
    (rep : QuadraticAtScale a w scale) (pos : ∀ i, 0 < w i) {u : α} (largest : ∀ i, w i ≤ w u)
    {v z : α} (uv : u ≠ v) (uz : u ≠ z) (vz : v ≠ z) :
    w u+w v+w z ≤ a ∨ (w v+w z ≤ a ∧ a+w v+w z ≤ w u) := by
  by_cases order : w z ≤ w v
  · exact three_arm_necessary (pos z) order (largest v) nz (triple_restriction rep uv uz vz)
  · have other := three_arm_necessary (pos v) (by omega : w v ≤ w z) (largest z) nz
      (triple_restriction rep uz uv (Ne.symm vz))
    omega

omit [DecidableEq α] in
theorem bilinear_symmetry_sum (q r : α → α → Int)
    (same : ∀ i j, q i j+q j i = r i j+r j i) (s : α → Int) :
    bilinear q s s = bilinear r s s := by
  have swapped (p : α → α → Int) :
      (∑ i, ∑ j, p j i*s i*s j) = bilinear p s s := by
    rw [Finset.sum_comm]
    unfold bilinear
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have equality : (∑ i, ∑ j, (q i j+q j i)*s i*s j) =
      ∑ i, ∑ j, (r i j+r j i)*s i*s j := by
    simp only [same]
  simp only [add_mul,Finset.sum_add_distrib] at equality
  change bilinear q s s+bilinear (fun i j => q j i) s s =
    bilinear r s s+bilinear (fun i j => r j i) s s at equality
  have swapQ : bilinear (fun i j => q j i) s s = bilinear q s s := swapped q
  have swapR : bilinear (fun i j => r j i) s s = bilinear r s s := swapped r
  rw [swapQ,swapR] at equality
  omega

theorem quadratic_samples {a scale : Int} {w : α → Int} {k : Int} {q : α → α → Int}
    (rep : ∀ s : α → Int, (∀ i, SpinValue (s i)) → scale*boundary a w s = k+bilinear q s s) :
    k = scale*min 0 a ∧
      (∀ i, scale*min 0 (a-|w i|) = k+q i i) ∧
      (∀ i j, i ≠ j → scale*min 0 (a-|w i+w j|) = k+q i i+q j j+(q i j+q j i)) := by
  have zero := rep (fun _ => 0) (by intro i; simp [SpinValue])
  refine ⟨?_,?_,?_⟩
  · simpa [boundary,field,bilinear] using zero.symm
  · intro i
    have e := rep (spike i 1) (spike_valid i (by simp [SpinValue]))
    simpa [boundary,field_spike,bilinear_spike] using e
  · intro i j distinct
    have one : SpinValue 1 := by simp [SpinValue]
    have e := rep (addSpin (spike i 1) (spike j 1)) (pair_valid distinct one one)
    simp only [boundary,field_add,field_spike,bilinear_add_left,bilinear_add_right,bilinear_spike,mul_one] at e
    linarith only [e]

#print axioms triple_restriction
#print axioms pivot_pair_bounds
#print axioms bilinear_symmetry_sum
#print axioms quadratic_samples

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ManyArmObjective

