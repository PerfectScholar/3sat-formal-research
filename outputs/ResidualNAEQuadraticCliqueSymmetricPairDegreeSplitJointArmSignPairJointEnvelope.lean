import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairJointSupport

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective
set_option maxHeartbeats 3500000

def thresholdEnvelope (p : ThresholdModel) (r : Nat) : Prop :=
  ∀ s,Ternary s→(energy p.1 s-p.2).natAbs≤r

def modelAbsMass (m : Model) : Nat :=
  (m.1.map fun d=>d.2.natAbs).sum+(m.2.map fun w=>w.2.natAbs).sum

def thresholdRadius (p : ThresholdModel) : Nat := modelAbsMass p.1+p.2.natAbs

private theorem int_sum_abs_le {α : Type} (xs : List α) (f : α→Int) (g : α→Nat)
    (h : ∀ a∈xs,(f a).natAbs≤g a) : ((xs.map f).sum).natAbs≤(xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    have tail := ih (fun a am=>h a (List.mem_cons_of_mem _ am))
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (h x List.mem_cons_self) tail)

theorem model_energy_abs_le (m : Model) {s : Nat→Int} (valid : Ternary s) :
    (energy m s).natAbs≤modelAbsMass m := by
  have u : ((m.1.map (unary s)).sum).natAbs≤(m.1.map (fun d=>d.2.natAbs)).sum := by
    apply int_sum_abs_le
    intro d _
    rcases valid d.1 with h|h|h <;> simp [unary,h]
  have b : ((m.2.map (bond s)).sum).natAbs≤(m.2.map (fun w=>w.2.natAbs)).sum := by
    apply int_sum_abs_le
    intro d _
    rcases valid d.1.1 with h|h|h <;> rcases valid d.1.2 with k|k|k <;> simp [bond,h,k]
  exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add u b)

theorem threshold_radius_envelope (p : ThresholdModel) : thresholdEnvelope p (thresholdRadius p) := by
  intro s valid
  exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add_right (model_energy_abs_le p.1 valid) _)

theorem threshold_envelope_target {p : ThresholdModel} {r : Nat} (env : thresholdEnvelope p r) :
    p.2.natAbs≤r := by
  have zero := env (fun _=>0) (by intro i; simp)
  have e : energy p.1 (fun _=>0)=0 := by
    unfold energy
    have a : p.1.1.map (unary (fun _=>0))=p.1.1.map (fun _=>0) := by
      apply List.map_congr_left
      intro d _
      simp [unary]
    have b : p.1.2.map (bond (fun _=>0))=p.1.2.map (fun _=>0) := by
      apply List.map_congr_left
      intro w _
      simp [bond]
    rw [a,b,List.sum_map_zero,List.sum_map_zero,add_zero]
  rw [e,zero_sub,Int.natAbs_neg] at zero
  exact zero

theorem threshold_envelope_energy {p : ThresholdModel} {r : Nat} (env : thresholdEnvelope p r)
    {s : Nat→Int} (valid : Ternary s) : (energy p.1 s).natAbs≤2*r := by
  have a := env s valid
  have b := threshold_envelope_target env
  have tri := Int.natAbs_add_le (energy p.1 s-p.2) p.2
  rw [sub_add_cancel] at tri
  omega

theorem clear_spin_ternary (us : List Nat) {s : Nat→Int} (valid : Ternary s) :
    Ternary (clearSpin us s) := by
  intro i
  by_cases h : i∈us
  · simp [clearSpin,h]
  · simpa [clearSpin,h] using valid i

theorem general_joint_value_lift {m : Model} {bs : Charges} {cs : Members}
    (valid : GroupValid m bs cs) (fit : SampleFits (groupRamps m cs) bs)
    (threshold : Int) (s : Nat→Int) (ternary : Ternary s) :
    energy (generalJointModel m bs cs) s-jointThreshold m cs threshold=
      energy m (optimizeGroup m bs s cs)-threshold := by
  let t := optimizeGroup m bs s cs
  have orig := group_decomposition valid t
  rw [show groupCost m bs cs t=_ from optimize_attains valid s,
    show energy (clearModel m (groupNames cs)) t=_ from optimize_clear m bs cs s,
    normalized_ramps_exact] at orig
  change energy m (optimizeGroup m bs s cs)=energy (clearModel m (groupNames cs)) s+
    (listOffset (groupInput m cs)+profile (normalizedRamps (groupInput m cs)) (fieldRows bs s).natAbs) at orig
  rw [general_joint_energy fit s ternary,jointThreshold]
  unfold groupRamps
  omega

theorem general_joint_envelope {m : Model} {bs : Charges} {cs : Members} {threshold : Int} {r : Nat}
    (valid : GroupValid m bs cs) (fit : SampleFits (groupRamps m cs) bs)
    (env : thresholdEnvelope (m,threshold) r) :
    thresholdEnvelope (generalJointModel m bs cs,jointThreshold m cs threshold) r := by
  intro s ternary
  change (energy (generalJointModel m bs cs) s-jointThreshold m cs threshold).natAbs≤r
  rw [general_joint_value_lift valid fit threshold s ternary]
  exact env _ (optimize_ternary m bs s cs ternary)

theorem try_sign_pair_joint_envelope {p : ThresholdModel×Nat} {out : ThresholdModel} {r : Nat}
    (hit : trySignPairJoint p=some out) (env : thresholdEnvelope p.1 r) : thresholdEnvelope out r := by
  obtain ⟨_,fit,eq⟩ := try_sign_pair_joint_output hit
  rw [eq]
  exact general_joint_envelope (members_valid p.1.1 _ (primitive_names p.1.1 p.2)) fit env

theorem auto_sign_pair_joint_envelope {p out : ThresholdModel} {r : Nat}
    (hit : autoSignPairJoint p=some out) (env : thresholdEnvelope p r) : thresholdEnvelope out r := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some u => exact try_sign_pair_joint_envelope (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,u)=some out) env

theorem general_joint_profile_bound {m : Model} {bs : Charges} {cs : Members} {threshold : Int} {r : Nat}
    (valid : GroupValid m bs cs) (fit : SampleFits (groupRamps m cs) bs)
    (env : thresholdEnvelope (m,threshold) r) {s : Nat→Int} (ternary : Ternary s) :
    (signedProfile (groupRamps m cs) (fieldRows bs s)).natAbs≤4*r := by
  have next := general_joint_envelope valid fit env
  have a := threshold_envelope_energy next ternary
  have b := threshold_envelope_energy env (clear_spin_ternary (groupNames cs) ternary)
  change (energy (generalJointModel m bs cs) s).natAbs≤2*r at a
  change (energy m (clearSpin (groupNames cs) s)).natAbs≤2*r at b
  have eq := general_joint_energy fit s ternary
  rw [clear_model_energy] at eq
  have same : signedProfile (groupRamps m cs) (fieldRows bs s)=
      energy (generalJointModel m bs cs) s-energy m (clearSpin (groupNames cs) s) := by
    unfold signedProfile
    omega
  rw [same]
  exact (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add a b).trans_eq (by omega))

theorem sampled_pair_distinct {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    {p : (Nat×Int)×(Nat×Int)} (mem : p∈CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs bs) :
    p.1.1≠p.2.1 := by
  induction bs with
  | nil => contradiction
  | cons d bs ih =>
    obtain ⟨away,nd⟩ := List.nodup_cons.mp unique
    rw [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs_cons] at mem
    rcases List.mem_append.mp mem with first | later
    · obtain ⟨e,em,rfl⟩ := List.mem_map.mp first
      intro same
      exact away (same.symm ▸ List.mem_map_of_mem em)
    · exact ih nd later

theorem general_joint_patch_coefficients_bound {m : Model} {bs : Charges} {cs : Members}
    {threshold : Int} {r : Nat} (valid : GroupValid m bs cs) (unique : (bs.map Prod.fst).Nodup)
    (fit : SampleFits (groupRamps m cs) bs) (env : thresholdEnvelope (m,threshold) r) :
    (∀ d∈(sampledPatch (groupRamps m cs) bs).1,d.2.natAbs≤4*r) ∧
    (∀ w∈(sampledPatch (groupRamps m cs) bs).2,w.2.natAbs≤12*r) := by
  let rs := groupRamps m cs
  have single (d : Nat×Int) (mem : d∈bs) : (signedProfile rs d.2).natAbs≤4*r := by
    have h := general_joint_profile_bound valid fit env (single_spin_ternary d.1 (x:=1) (by simp [SpinValue]))
    rw [field_single_row unique mem,mul_one] at h
    exact h
  constructor
  · intro d mem
    obtain ⟨a,am,rfl⟩ := List.mem_map.mp mem
    exact single a am
  · intro w mem
    obtain ⟨p,pm,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,h⟩ := sampled_pair_members pm
    have distinct := sampled_pair_distinct unique pm
    let a := singleSpin p.1.1 1
    let b := singleSpin p.2.1 1
    have adh : DisjointSpinSupports a b := by
      intro i
      by_cases h : i=p.1.1
      · exact Or.inr (by simp [b,singleSpin,h,distinct])
      · exact Or.inl (by simp [a,singleSpin,h])
    have ternary := disjoint_spin_add_ternary (single_spin_ternary p.1.1 (x:=1) (by simp [SpinValue]))
      (single_spin_ternary p.2.1 (x:=1) (by simp [SpinValue])) adh
    have sum := general_joint_profile_bound valid fit env ternary
    change (signedProfile rs (fieldRows bs (fun i=>a i+b i))).natAbs≤4*r at sum
    rw [field_add_spin] at sum
    change (signedProfile rs (fieldRows bs (singleSpin p.1.1 1)+fieldRows bs (singleSpin p.2.1 1))).natAbs≤4*r at sum
    rw [field_single_row unique l,field_single_row unique h,mul_one,mul_one] at sum
    have one := single p.1 l
    have two := single p.2 h
    change (signedProfile rs (p.1.2+p.2.2)-signedProfile rs p.1.2-signedProfile rs p.2.2).natAbs≤12*r
    exact (Int.natAbs_sub_le _ _).trans (by
      have tri := Int.natAbs_sub_le (signedProfile rs (p.1.2+p.2.2)) (signedProfile rs p.1.2)
      omega)

def modelCoefficientBound (m : Model) (r : Nat) : Prop :=
  (∀ d∈m.1,d.2.natAbs≤r) ∧ (∀ w∈m.2,w.2.natAbs≤r)

theorem initial_model_coefficient_bound (p : ThresholdModel) :
    modelCoefficientBound p.1 (12*thresholdRadius p) := by
  constructor
  · intro d mem
    have h := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun d : Nat×Int=>d.2.natAbs) mem)
    unfold thresholdRadius modelAbsMass
    omega
  · intro w mem
    have h := List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map_of_mem (f:=fun w : Coupling=>w.2.natAbs) mem)
    unfold thresholdRadius modelAbsMass
    omega

theorem try_sign_pair_joint_coefficient_bound {p : ThresholdModel×Nat} {out : ThresholdModel} {r : Nat}
    (hit : trySignPairJoint p=some out) (env : thresholdEnvelope p.1 r)
    (bound : modelCoefficientBound p.1.1 (12*r)) : modelCoefficientBound out.1 (12*r) := by
  obtain ⟨_,fit,eq⟩ := try_sign_pair_joint_output hit
  have patch := general_joint_patch_coefficients_bound
    (members_valid p.1.1 _ (primitive_names p.1.1 p.2)) (primitive_base_labels_nodup p.1.1 p.2) fit env
  rw [eq]
  constructor
  · intro d mem
    rcases List.mem_append.mp mem with clear | added
    · exact bound.1 d (List.mem_filter.mp clear).1
    · have h := patch.1 d added
      omega
  · intro w mem
    rcases List.mem_append.mp mem with clear | added
    · exact bound.2 w (List.mem_filter.mp clear).1
    · exact patch.2 w added

theorem auto_sign_pair_joint_coefficient_bound {p out : ThresholdModel} {r : Nat}
    (hit : autoSignPairJoint p=some out) (env : thresholdEnvelope p r)
    (bound : modelCoefficientBound p.1 (12*r)) : modelCoefficientBound out.1 (12*r) := by
  cases h : findSignPairRoot p with
  | none => simp [autoSignPairJoint,h] at hit
  | some u => exact try_sign_pair_joint_coefficient_bound (by simpa [autoSignPairJoint,h] using hit :
      trySignPairJoint (p,u)=some out) env bound

#print axioms threshold_radius_envelope
#print axioms general_joint_value_lift
#print axioms auto_sign_pair_joint_envelope
#print axioms general_joint_patch_coefficients_bound
#print axioms auto_sign_pair_joint_coefficient_bound

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
