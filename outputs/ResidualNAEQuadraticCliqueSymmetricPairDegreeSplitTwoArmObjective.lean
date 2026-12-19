import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitOneSidedModelNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

open OneSidedObjective

set_option maxHeartbeats 3000000

def centerCost (a b c x y z : Int) : Int := a*x^2 + x*(b*y+c*z)

def projected (a b c y z : Int) : Int := min 0 (a-|b*y+c*z|)

def bestSpin (a b c y z : Int) : Int :=
  if a < |b*y+c*z| then if b*y+c*z ≤ 0 then 1 else -1 else 0

theorem projected_lower (a b c x y z : Int) (hx : SpinValue x) :
    projected a b c y z ≤ centerCost a b c x y z := by
  have h1 := le_abs_self (b*y+c*z)
  have h2 := neg_abs_le (b*y+c*z)
  have h3 := min_le_right 0 (a-|b*y+c*z|)
  have h4 := min_le_left 0 (a-|b*y+c*z|)
  rcases hx with rfl | rfl | rfl <;> norm_num [centerCost,projected] at * <;> omega

theorem best_spin_value (a b c y z : Int) : SpinValue (bestSpin a b c y z) := by
  unfold bestSpin
  split
  · split <;> norm_num [SpinValue]
  · norm_num [SpinValue]

theorem best_spin_exact (a b c y z : Int) :
    centerCost a b c (bestSpin a b c y z) y z = projected a b c y z := by
  by_cases active : a < |b*y+c*z|
  · by_cases pos : b*y+c*z ≤ 0
    · have low : a-|b*y+c*z| ≤ 0 := by omega
      rw [bestSpin,ite_eq_left active,ite_eq_left pos,projected,min_eq_right low,abs_of_nonpos pos]
      unfold centerCost
      ring
    · have nn : 0 ≤ b*y+c*z := by omega
      have low : a-|b*y+c*z| ≤ 0 := by omega
      rw [bestSpin,ite_eq_left active,ite_eq_right pos,projected,min_eq_right low,abs_of_nonneg nn]
      unfold centerCost
      ring
  · simp [bestSpin,active,centerCost,projected,min_eq_left (by omega : 0 ≤ a-|b*y+c*z|)]

def f00 (a : Int) : Int := min 0 a
def f10 (a b : Int) : Int := min 0 (a-|b|)
def f11 (a b c : Int) : Int := min 0 (a-|b+c|)
def f1m (a b c : Int) : Int := min 0 (a-|b-c|)

def Closure (a b c : Int) : Prop :=
  f11 a b c+f1m a b c = 2*(f10 a b+f10 a c-f00 a)

def newConst (a : Int) : Int := 2*f00 a
def newDiag (a b : Int) : Int := 2*(f10 a b-f00 a)
def newBond (a b c : Int) : Int := f11 a b c-f1m a b c

def quad (k d e j y z : Int) : Int := k+d*y^2+e*z^2+j*y*z

theorem closure_representation (a b c : Int) (h : Closure a b c) (y z : Int)
    (hy : SpinValue y) (hz : SpinValue z) :
    2*projected a b c y z =
      quad (newConst a) (newDiag a b) (newDiag a c) (newBond a b c) y z := by
  unfold Closure at h
  have both : |-b+ -c|=|b+c| := by rw [show -b+ -c=-(b+c) by ring,abs_neg]
  have cross : |-b+c|=|b-c| := by rw [show -b+c=-(b-c) by ring,abs_neg]
  have other : |b+ -c|=|b-c| := by rw [sub_eq_add_neg]
  rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
    simp [projected,quad,newConst,newDiag,newBond,f00,f10,f11,f1m,abs_neg] at h ⊢
  all_goals
    try rw [both]
    try rw [cross]
    try rw [other]
    omega

theorem closure_necessary (a b c scale k d e j : Int) (nz : scale ≠ 0)
    (rep : ∀ y z : Int, SpinValue y → SpinValue z →
      scale*projected a b c y z = quad k d e j y z) : Closure a b c := by
  have h00 := rep 0 0 (by simp [SpinValue]) (by simp [SpinValue])
  have h10 := rep 1 0 (by simp [SpinValue]) (by simp [SpinValue])
  have h01 := rep 0 1 (by simp [SpinValue]) (by simp [SpinValue])
  have h11 := rep 1 1 (by simp [SpinValue]) (by simp [SpinValue])
  have h1m := rep 1 (-1) (by simp [SpinValue]) (by simp [SpinValue])
  norm_num [projected,quad] at h00 h10 h01 h11 h1m
  have same : scale*(f11 a b c+f1m a b c) = scale*(2*(f10 a b+f10 a c-f00 a)) := by
    unfold f11 f1m f10 f00
    rw [sub_eq_add_neg b c]
    linarith only [h00,h10,h01,h11,h1m]
  exact mul_left_cancel₀ nz same

theorem closure_ordered_positive (a b c : Int) (hc : 0 < c) (hb : c ≤ b) :
    Closure a b c ↔
      b+c ≤ a ∨ (c ≤ a ∧ a+c ≤ b) ∨ (3*a = b+c ∧ b < 2*c) := by
  unfold Closure f11 f1m f10 f00
  rw [abs_of_nonneg (by omega : 0 ≤ b+c),abs_of_nonneg (by omega : 0 ≤ b-c),
    abs_of_nonneg (by omega : 0 ≤ b),abs_of_nonneg (by omega : 0 ≤ c)]
  omega

theorem nonfixed_control :
    Closure 2 3 3 ∧ ¬ Closure 1 3 3 ∧
      ¬ (|3|+|3| ≤ (2:Int)) ∧
      ¬ (|3| ≤ (2:Int) ∧ (2:Int)-3+|3| ≤ 0) := by
  norm_num [Closure,f00,f10,f11,f1m]

#print axioms best_spin_exact
#print axioms closure_representation
#print axioms closure_necessary
#print axioms closure_ordered_positive
#print axioms nonfixed_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TwoArmObjective

