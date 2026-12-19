import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitTwoArmNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ThreeArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def minimized (a b c d x y z : Int) : Int := min 0 (a-|b*x+c*y+d*z|)

def tripleQuad (k p q r j l m x y z : Int) : Int :=
  k+p*x^2+q*y^2+r*z^2+j*x*y+l*x*z+m*y*z

def QuadraticAtScale (a b c d scale : Int) : Prop :=
  ∃ k p q r j l m : Int, ∀ x y z : Int, SpinValue x → SpinValue y → SpinValue z →
    scale*minimized a b c d x y z = tripleQuad k p q r j l m x y z

theorem restricted_pairs {a b c d scale : Int} (nz : scale ≠ 0) (rep : QuadraticAtScale a b c d scale) :
    Closure a b c ∧ Closure a b d ∧ Closure a c d := by
  obtain ⟨k,p,q,r,j,l,m,eq⟩ := rep
  have zero : SpinValue 0 := by simp [SpinValue]
  refine ⟨closure_necessary a b c scale k p q j nz ?_,
    closure_necessary a b d scale k p r l nz ?_,
    closure_necessary a c d scale k q r m nz ?_⟩
  · intro x y hx hy
    simpa [minimized,projected,tripleQuad,quad] using eq x y 0 hx hy zero
  · intro x z hx hz
    simpa [minimized,projected,tripleQuad,quad] using eq x 0 z hx zero hz
  · intro y z hy hz
    simpa [minimized,projected,tripleQuad,quad] using eq 0 y z zero hy hz

theorem triple_plus_identity {a b c d scale : Int} (nz : scale ≠ 0) (rep : QuadraticAtScale a b c d scale) :
    minimized a b c d 1 1 1 =
      f11 a b c+f11 a b d+f11 a c d-f10 a b-f10 a c-f10 a d+f00 a := by
  obtain ⟨k,p,q,r,j,l,m,eq⟩ := rep
  have zero : SpinValue 0 := by simp [SpinValue]
  have one : SpinValue 1 := by simp [SpinValue]
  have h000 := eq 0 0 0 zero zero zero
  have h100 := eq 1 0 0 one zero zero
  have h010 := eq 0 1 0 zero one zero
  have h001 := eq 0 0 1 zero zero one
  have h110 := eq 1 1 0 one one zero
  have h101 := eq 1 0 1 one zero one
  have h011 := eq 0 1 1 zero one one
  have h111 := eq 1 1 1 one one one
  have same : scale*minimized a b c d 1 1 1 =
      scale*(f11 a b c+f11 a b d+f11 a c d-f10 a b-f10 a c-f10 a d+f00 a) := by
    norm_num [minimized,tripleQuad] at h000 h100 h010 h001 h110 h101 h011 h111
    simp only [minimized,f11,f10,f00,mul_one,mul_add,mul_sub]
    rw [h111,h110,h101,h011,h100,h010,h001,h000]
    ring
  exact mul_left_cancel₀ nz same

theorem triple_minus_identity {a b c d scale : Int} (nz : scale ≠ 0) (rep : QuadraticAtScale a b c d scale) :
    minimized a b c d 1 (-1) (-1) =
      f1m a b c+f1m a b d+f11 a c d-f10 a b-f10 a c-f10 a d+f00 a := by
  obtain ⟨k,p,q,r,j,l,m,eq⟩ := rep
  have zero : SpinValue 0 := by simp [SpinValue]
  have one : SpinValue 1 := by simp [SpinValue]
  have neg : SpinValue (-1) := by simp [SpinValue]
  have h000 := eq 0 0 0 zero zero zero
  have h100 := eq 1 0 0 one zero zero
  have h010 := eq 0 (-1) 0 zero neg zero
  have h001 := eq 0 0 (-1) zero zero neg
  have h110 := eq 1 (-1) 0 one neg zero
  have h101 := eq 1 0 (-1) one zero neg
  have h011 := eq 0 (-1) (-1) zero neg neg
  have h111 := eq 1 (-1) (-1) one neg neg
  norm_num [minimized,tripleQuad] at h000 h100 h010 h001 h110 h101 h011 h111
  have both : |-c + -d|=|c+d| := by rw [show -c+ -d=-(c+d) by ring,abs_neg]
  rw [both] at h011
  have same : scale*minimized a b c d 1 (-1) (-1) =
      scale*(f1m a b c+f1m a b d+f11 a c d-f10 a b-f10 a c-f10 a d+f00 a) := by
    simp only [minimized,f1m,f11,f10,f00,mul_one,mul_neg_one,mul_add,mul_sub]
    rw [sub_eq_add_neg b c,sub_eq_add_neg b d,h111,h110,h101,h011,h100,h010,h001,h000]
    ring
  exact mul_left_cancel₀ nz same

theorem three_arm_necessary {a b c d scale : Int} (hd : 0 < d) (hc : d ≤ c) (hb : c ≤ b)
    (nz : scale ≠ 0) (rep : QuadraticAtScale a b c d scale) :
    b+c+d ≤ a ∨ (c+d ≤ a ∧ a+c+d ≤ b) := by
  obtain ⟨bc,bd,cd⟩ := restricted_pairs nz rep
  have plus := triple_plus_identity nz rep
  have minus := triple_minus_identity nz rep
  have cp : 0 < c := by omega
  have bcCases := (closure_ordered_positive a b c cp hb).mp bc
  have cdCases := (closure_ordered_positive a c d hd hc).mp cd
  unfold minimized f11 f10 f00 at plus
  norm_num at plus
  rw [abs_of_nonneg (by omega : 0 ≤ b+c+d),
    abs_of_nonneg (by omega : 0 ≤ b+c),abs_of_nonneg (by omega : 0 ≤ b+d),
    abs_of_nonneg (by omega : 0 ≤ c+d),abs_of_nonneg (by omega : 0 ≤ b),
    abs_of_nonneg (by omega : 0 ≤ c),abs_of_nonneg (by omega : 0 ≤ d)] at plus
  rcases bcCases with high | middle | special
  · left
    omega
  · right
    have highCD : c+d ≤ a := by omega
    refine ⟨highCD,?_⟩
    have nonpos := min_le_left 0 (a-|b*1+c*(-1)+d*(-1)|)
    unfold minimized f1m f11 f10 f00 at minus
    norm_num at minus nonpos
    rw [abs_of_nonneg (by omega : 0 ≤ b-c),
      abs_of_nonneg (by omega : 0 ≤ b-d),abs_of_nonneg (by omega : 0 ≤ c+d),
      abs_of_nonneg (by omega : 0 ≤ b),abs_of_nonneg (by omega : 0 ≤ c),
      abs_of_nonneg (by omega : 0 ≤ d)] at minus
    omega
  · exfalso
    omega

theorem three_arm_sufficient {a b c d : Int} (hd : 0 < d) (hc : d ≤ c) (hb : c ≤ b)
    (h : b+c+d ≤ a ∨ (c+d ≤ a ∧ a+c+d ≤ b)) : QuadraticAtScale a b c d 1 := by
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  rcases h with high | middle
  · refine ⟨0,0,0,0,0,0,0,?_⟩
    intro x y z hx hy hz
    have spinBound (k v : Int) (hk : 0 ≤ k) (hv : SpinValue v) : -k ≤ k*v ∧ k*v ≤ k := by
      rcases hv with rfl | rfl | rfl <;> simp <;> omega
    have xBound := spinBound b x (by omega) hx
    have yBound := spinBound c y (by omega) hy
    have zBound := spinBound d z (by omega) hz
    have bound : |b*x+c*y+d*z| ≤ a := by
      rw [abs_le]
      omega
    simp [minimized,tripleQuad,min_eq_left (by omega : 0 ≤ a-|b*x+c*y+d*z|)]
  · refine ⟨0,a-b,0,0,-c,-d,0,?_⟩
    intro x y z hx hy hz
    have off : |c*y+d*z| ≤ c+d := by
      rw [abs_le]
      rcases hy with rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl <;>
        simp <;> omega
    have offLo := (abs_le.mp off).1
    have offHi := (abs_le.mp off).2
    rcases hx with rfl | rfl | rfl
    · have nonpos : b*(-1)+c*y+d*z ≤ 0 := by omega
      have active : a-|b*(-1)+c*y+d*z| ≤ 0 := by rw [abs_of_nonpos nonpos]; omega
      rw [minimized,min_eq_right active,abs_of_nonpos nonpos]
      unfold tripleQuad
      ring
    · have active : 0 ≤ a-|b*0+c*y+d*z| := by simp; omega
      rw [minimized,min_eq_left active]
      simp [tripleQuad]
    · have nonneg : 0 ≤ b*1+c*y+d*z := by omega
      have active : a-|b*1+c*y+d*z| ≤ 0 := by rw [abs_of_nonneg nonneg]; omega
      rw [minimized,min_eq_right active,abs_of_nonneg nonneg]
      unfold tripleQuad
      ring

theorem three_arm_exact {a b c d : Int} (hd : 0 < d) (hc : d ≤ c) (hb : c ≤ b) :
    (∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale a b c d scale) ↔
      b+c+d ≤ a ∨ (c+d ≤ a ∧ a+c+d ≤ b) := by
  constructor
  · rintro ⟨scale,nz,rep⟩
    exact three_arm_necessary hd hc hb nz rep
  · intro h
    exact ⟨1,by decide,three_arm_sufficient hd hc hb h⟩

theorem exceptional_pairs_fail_together :
    Closure 2 3 3 ∧ ¬ (∃ scale : Int, scale ≠ 0 ∧ QuadraticAtScale 2 3 3 3 scale) := by
  constructor
  · exact nonfixed_control.1
  · rw [three_arm_exact (by decide) (by decide) (by decide)]
    decide

#print axioms restricted_pairs
#print axioms triple_plus_identity
#print axioms triple_minus_identity
#print axioms three_arm_necessary
#print axioms three_arm_exact
#print axioms exceptional_pairs_fail_together

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.ThreeArmObjective

