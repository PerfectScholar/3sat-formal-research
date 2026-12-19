import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSubsetTagDefect

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem subset_tag_radius (M : Nat) (xs : List Nat) (i : Nat) :
    baseRadius (subsetTagRows M xs i)=2*M*5^i*tagOnes xs.length+xs.sum := by
  induction xs generalizing i with
  | nil => simp [subsetTagRows,baseRadius,tagOnes]
  | cons a xs ih =>
    change (M*5^i+a)+ (M*5^i+baseRadius (subsetTagRows M xs (i+1)))=_
    rw [ih]
    simp only [List.length_cons,List.sum_cons,tagOnes,pow_succ]
    ring

theorem subset_defect_radius_strict (xs : List Nat) (T : Nat)
    (size : 2≤xs.length) (target : T≤xs.sum) :
    tagTarget xs T<baseRadius (subsetDefectRows xs T) := by
  unfold subsetDefectRows tagTarget
  rw [subset_tag_radius]
  simp only [pow_zero,mul_one]
  have ones := tag_ones_pow_le xs.length 0 (by omega)
  simp only [pow_zero] at ones
  have pos : 0<(xs.sum+T+1)*tagOnes xs.length := Nat.mul_pos (by omega) (by omega)
  nlinarith only [pos,target]

theorem subset_defect_tail_not_fit (xs : List Nat) (T : Nat)
    (size : 2≤xs.length) (target : T≤xs.sum) :
    ¬ SampleFits (pointDefectRamps (subsetDefectRadius xs T) (tagTarget xs T)) (subsetDefectRows xs T) := by
  let t := tagTarget xs T
  let bs := subsetDefectRows xs T
  let R := subsetDefectRadius xs T
  have positive : 0<t := tag_target_positive xs T size
  have inside : t≤R := by unfold R subsetDefectRadius; omega
  have bound : baseRadius bs≤R := by unfold R subsetDefectRadius bs; omega
  have samples : ∀ e ∈ bs, signedProfile (pointDefectRamps R t) e.2=0 := by
    intro e he
    obtain ⟨j,_,hi,pos,small⟩ := subset_tag_row_bound (xs.sum+T+1) xs 0 he
    have tags := tag_ones_pow_strict xs.length j size (by omega)
    have scale := Nat.mul_le_mul_left (xs.sum+T+1) (show 5^j+1≤tagOnes xs.length by omega)
    rw [Nat.mul_add,mul_one] at scale
    have lt : e.2<(t:Int) := by unfold t tagTarget; omega
    have abs : (e.2.natAbs:Int)=e.2 := Int.ofNat_natAbs_of_nonneg pos
    rw [point_defect_tail R t positive inside _ ((row_weight_bound bs he).trans bound),abs,
      min_eq_left (by omega)]
    ring
  intro fit
  have eq := zero_radius_necessary (subset_tag_labels_nodup (xs.sum+T+1) xs 0) samples fit
  have strict : t<baseRadius bs := subset_defect_radius_strict xs T size target
  change signedProfile (pointDefectRamps R t) (baseRadius bs:Int)=0 at eq
  rw [point_defect_tail R t positive inside _ (by simpa using bound),Int.natAbs_natCast,
    min_eq_right (by omega)] at eq
  omega

#print axioms subset_defect_radius_strict
#print axioms subset_defect_tail_not_fit

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

