import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmStrictCurvatureWidth

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def centeredThreshold (r j : Nat) : Nat := r*(2*j+1)

def centeredRamps (r n : Nat) : Ramps :=
  (List.range n).map fun j => (centeredThreshold r j,1)

theorem centered_ramps_succ (r n : Nat) :
    centeredRamps r (n+1)=centeredRamps r n++[(centeredThreshold r n,1)] := by
  simp [centeredRamps,List.range_succ]

theorem centered_profile_succ (r n k : Nat) :
    profile (centeredRamps r (n+1)) k=profile (centeredRamps r n) k+rampValue (centeredThreshold r n) k := by
  rw [centered_ramps_succ,profile_append]
  simp [profile]

theorem centered_active_profile (r n k : Nat)
    (active : (r:Int)*(2*(n:Int)) ≤ (k:Int)+(r:Int)) :
    profile (centeredRamps r n) k=(r:Int)*(n:Int)^2-(n:Int)*(k:Int) := by
  induction n with
  | zero => simp [centeredRamps,profile]
  | succ n ih =>
    have prior : (r:Int)*(2*(n:Int)) ≤ (k:Int)+(r:Int) := by
      push_cast at active
      nlinarith only [active,show 0 ≤ (r:Int) by omega]
    rw [centered_profile_succ,ih prior]
    have hit : ((centeredThreshold r n:Int))≤(k:Int) := by
      unfold centeredThreshold
      push_cast at active ⊢
      linarith only [active]
    rw [rampValue,min_eq_right (by omega)]
    unfold centeredThreshold
    push_cast
    ring

theorem centered_cell_profile (r n q k : Nat) (covered : q≤n)
    (lower : (r:Int)*(2*(q:Int)) ≤ (k:Int)+(r:Int))
    (upper : (k:Int) ≤ (r:Int)*(2*(q:Int))+(r:Int)) :
    profile (centeredRamps r n) k=(r:Int)*(q:Int)^2-(q:Int)*(k:Int) := by
  induction n with
  | zero =>
    have z : q=0 := by omega
    simp [z,centeredRamps,profile]
  | succ n ih =>
    by_cases h : q≤n
    · have le : (r:Int)*(q:Int) ≤ (r:Int)*(n:Int) :=
        mul_le_mul_of_nonneg_left (by omega) (by omega)
      have away : (k:Int) ≤ (centeredThreshold r n:Int) := by
        unfold centeredThreshold
        push_cast
        linarith only [upper,le]
      rw [centered_profile_succ,ih h,rampValue,min_eq_left (by omega),add_zero]
    · have eq : q=n+1 := by omega
      rw [eq] at lower ⊢
      exact centered_active_profile r (n+1) k lower

theorem centered_nonnegative (r n : Nat) (q s : Int) (positive : 0<r)
    (qpos : 0 ≤ q) (covered : q.natAbs ≤ n) (lo : -(r:Int) ≤ s) (hi : s ≤ (r:Int)) :
    signedProfile (centeredRamps r n) (2*(r:Int)*q+s)=
      -(r:Int)*q^2-q*s := by
  by_cases zero : q=0
  · subst q
    have upper : ((s.natAbs:Int))≤(r:Int) := by rw [Int.natCast_natAbs,abs_le]; exact ⟨lo,hi⟩
    have e := centered_cell_profile r n 0 s.natAbs (by omega)
      (by simp; positivity) (by simpa using upper)
    simpa [signedProfile] using e
  · have qone : 1≤q := by omega
    have hg : 0≤2*(r:Int)*q+s := by
      nlinarith only [mul_nonneg (show 0≤(r:Int) by omega) (show 0≤q-1 by omega),lo,
        show (0:Int)≤r by omega]
    have hcast : ((2*(r:Int)*q+s).natAbs:Int)=2*(r:Int)*q+s := Int.ofNat_natAbs_of_nonneg hg
    have qc : (q.natAbs:Int)=q := Int.ofNat_natAbs_of_nonneg qpos
    have low : (r:Int)*(2*(q.natAbs:Int))≤((2*(r:Int)*q+s).natAbs:Int)+(r:Int) := by
      rw [qc,hcast]
      linarith only [lo]
    have up : ((2*(r:Int)*q+s).natAbs:Int)≤(r:Int)*(2*(q.natAbs:Int))+(r:Int) := by
      rw [qc,hcast]
      linarith only [hi]
    have e := centered_cell_profile r n q.natAbs (2*(r:Int)*q+s).natAbs covered low up
    rw [qc,hcast] at e
    unfold signedProfile
    rw [e]
    ring

theorem centered_profile_exact (r n : Nat) (q s : Int) (positive : 0<r)
    (covered : q.natAbs ≤ n) (lo : -(r:Int) ≤ s) (hi : s ≤ (r:Int)) :
    signedProfile (centeredRamps r n) (2*(r:Int)*q+s)=
      -(r:Int)*q^2-q*s := by
  by_cases pos : 0≤q
  · exact centered_nonnegative r n q s positive pos covered lo hi
  · have neg := centered_nonnegative r n (-q) (-s) positive (by omega)
      (by simpa using covered) (by omega) (by omega)
    rw [show 2*(r:Int)*(-q)+ -s= -(2*(r:Int)*q+s) by ring,signed_profile_even] at neg
    rw [neg]
    ring

#print axioms centered_cell_profile
#print axioms centered_profile_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

