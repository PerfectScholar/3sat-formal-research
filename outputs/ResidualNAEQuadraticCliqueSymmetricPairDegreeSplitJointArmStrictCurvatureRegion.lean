import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

def SignSpins (s : Nat → Int) : Prop := ∀ i, s i = -1 ∨ s i = 1

def midSpin (s t : Nat → Int) : Nat → Int := fun i => if s i=t i then s i else 0

def diffSpin (s t : Nat → Int) : Nat → Int := fun i => if s i=t i then 0 else s i

theorem sign_ternary {s : Nat → Int} (valid : SignSpins s) : Ternary s := by
  intro i
  rcases valid i with h | h
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

theorem midpoint_ternary {s t : Nat → Int} (hs : SignSpins s) :
    Ternary (midSpin s t) ∧ Ternary (diffSpin s t) := by
  constructor
  · intro i
    unfold midSpin
    split
    · exact sign_ternary hs i
    · simp
  · intro i
    unfold diffSpin
    split
    · simp
    · exact sign_ternary hs i

theorem sign_decompose {s t : Nat → Int} (hs : SignSpins s) (ht : SignSpins t) :
    s=(fun i => midSpin s t i+diffSpin s t i) ∧ t=(fun i => midSpin s t i-diffSpin s t i) := by
  constructor
  · funext i
    by_cases h : s i=t i <;> simp [midSpin,diffSpin,h]
  · funext i
    rcases hs i with h | h <;> rcases ht i with k | k <;> simp [midSpin,diffSpin,h,k]

theorem field_add_spin (bs : Charges) (s t : Nat → Int) :
    fieldRows bs (fun i => s i+t i)=fieldRows bs s+fieldRows bs t := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    simp only [fieldRows,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem field_sub_spin (bs : Charges) (s t : Nat → Int) :
    fieldRows bs (fun i => s i-t i)=fieldRows bs s-fieldRows bs t := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    simp only [fieldRows,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem energy_parallelogram (m : Model) (s t : Nat → Int) :
    energy m (fun i => s i+t i)+energy m (fun i => s i-t i)=2*energy m s+2*energy m t := by
  have charges (ds : Charges) :
      (ds.map (unary (fun i => s i+t i))).sum+(ds.map (unary (fun i => s i-t i))).sum=
        2*(ds.map (unary s)).sum+2*(ds.map (unary t)).sum := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      simp only [List.map_cons,List.sum_cons,unary] at ih ⊢
      linarith only [ih]
  have bonds (ws : List Coupling) :
      (ws.map (bond (fun i => s i+t i))).sum+(ws.map (bond (fun i => s i-t i))).sum=
        2*(ws.map (bond s)).sum+2*(ws.map (bond t)).sum := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.map_cons,List.sum_cons,bond] at ih ⊢
      linarith only [ih]
  unfold energy
  linarith only [charges m.1,bonds m.2]

def signedRegion (rs : Ramps) (h : Int) : Bool × Nat := (decide (h<0),segmentIndex rs h.natAbs)

theorem segment_midpoint {rs : Ramps} {a b c : Nat} (lo : a ≤ c) (hi : c ≤ b)
    (mid : a+b=2*c) (same : segmentIndex rs a=segmentIndex rs b) :
    profile rs a+profile rs b=2*profile rs c := by
  have ac := segment_index_mono rs lo
  have cb := segment_index_mono rs hi
  have sameAC : segmentIndex rs a=segmentIndex rs c := by omega
  obtain ⟨massB,momentB⟩ := same_segment rs (le_trans lo hi) same
  obtain ⟨massC,momentC⟩ := same_segment rs lo sameAC
  rw [profile_affine rs a,profile_affine rs b,profile_affine rs c,← massB,← massC,← momentB,← momentC]
  have eq : (a:Int)+(b:Int)=2*(c:Int) := by exact_mod_cast mid
  linear_combination -(prefixMass rs a:Int)*eq

theorem signed_region_midpoint {rs : Ramps} {a b c : Int} (mid : a+b=2*c)
    (same : signedRegion rs a=signedRegion rs b) :
    signedProfile rs a+signedProfile rs b=2*signedProfile rs c := by
  have sign := congrArg Prod.fst same
  have seg := congrArg Prod.snd same
  change decide (a<0)=decide (b<0) at sign
  change segmentIndex rs a.natAbs=segmentIndex rs b.natAbs at seg
  have absMid : a.natAbs+b.natAbs=2*c.natAbs := by
    by_cases neg : a<0
    · have nb : b<0 := by simpa [neg] using sign.symm
      have nc : c≤0 := by omega
      have ea : a.natAbs = (-a).natAbs := by simp
      rw [ea,show b.natAbs=(-b).natAbs by simp,show c.natAbs=(-c).natAbs by simp]
      have h : ((-a).natAbs:Int)+((-b).natAbs:Int)=2*((-c).natAbs:Int) := by
        rw [Int.ofNat_natAbs_of_nonneg (by omega : 0≤ -a),Int.ofNat_natAbs_of_nonneg (by omega : 0≤ -b),
          Int.ofNat_natAbs_of_nonneg (by omega : 0≤ -c)]
        omega
      exact_mod_cast h
    · have nb : ¬b<0 := by simpa [neg] using sign
      have h : (a.natAbs:Int)+(b.natAbs:Int)=2*(c.natAbs:Int) := by
        rw [Int.ofNat_natAbs_of_nonneg (by omega : 0≤a),Int.ofNat_natAbs_of_nonneg (by omega : 0≤b),
          Int.ofNat_natAbs_of_nonneg (by omega : 0≤c)]
        exact mid
      exact_mod_cast h
  unfold signedProfile
  by_cases order : a.natAbs≤b.natAbs
  · exact segment_midpoint (by omega) (by omega) absMid seg
  · rw [add_comm]
    exact segment_midpoint (by omega) (by omega) (by omega : b.natAbs+a.natAbs=2*c.natAbs) seg.symm

theorem strict_profile_zero {rs : Ramps} (positive : 0 < slope rs) {h : Int}
    (zero : signedProfile rs h=0) : h=0 := by
  by_contra nz
  have nonzero : 1 ≤ h.natAbs := by omega
  have first := profile_difference rs 0
  rw [profile_zero] at first
  have bound := profile_antitone rs nonzero
  change profile rs h.natAbs=0 at zero
  change profile rs 1-0= -(slope rs:Int) at first
  omega

theorem sign_fields_separate {rs : Ramps} {bs : Charges} (positive : 0 < slope rs)
    (fit : SampleFits rs bs) {s t : Nat → Int} (hs : SignSpins s) (ht : SignSpins t)
    (same : signedRegion rs (fieldRows bs s)=signedRegion rs (fieldRows bs t)) :
    fieldRows bs s=fieldRows bs t := by
  obtain ⟨a,b⟩ := sign_decompose hs ht
  obtain ⟨mv,dv⟩ := midpoint_ternary (t:=t) hs
  have sEq : fieldRows bs s=fieldRows bs (midSpin s t)+fieldRows bs (diffSpin s t) := by
    conv_lhs => rw [a]
    exact field_add_spin ..
  have tEq : fieldRows bs t=fieldRows bs (midSpin s t)-fieldRows bs (diffSpin s t) := by
    conv_lhs => rw [b]
    exact field_sub_spin ..
  have mid : fieldRows bs s+fieldRows bs t=2*fieldRows bs (midSpin s t) := by omega
  have affine := signed_region_midpoint mid same
  have para := energy_parallelogram (sampledPatch rs bs) (midSpin s t) (diffSpin s t)
  rw [← a,← b,fit s (sign_ternary hs),fit t (sign_ternary ht),fit _ mv,fit _ dv] at para
  have zero : signedProfile rs (fieldRows bs (diffSpin s t))=0 := by omega
  have eq := strict_profile_zero positive zero
  omega

#print axioms signed_region_midpoint
#print axioms sign_fields_separate

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

