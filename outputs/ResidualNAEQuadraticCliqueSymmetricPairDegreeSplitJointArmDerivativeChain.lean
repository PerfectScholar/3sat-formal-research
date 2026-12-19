import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPivotPatch

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective

set_option maxHeartbeats 3500000

def derivativeRows (rs : Ramps) (d : Nat × Int) (bs : Charges) : Charges :=
  bs.map fun e => (e.1,patchPairValue rs d.2 e.2)

def derivativeField (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) : Int :=
  fieldRows (derivativeRows rs d bs) s

def SampleFits (rs : Ramps) (bs : Charges) : Prop :=
  ∀ s : Nat → Int, Ternary s →
    energy (sampledPatch rs bs) s=signedProfile rs (fieldRows bs s)

def HeadFits (rs : Ramps) (d : Nat × Int) (bs : Charges) : Prop :=
  ∀ s : Nat → Int, Ternary s →
    signedProfile rs (d.2+fieldRows bs s) =
      signedProfile rs (fieldRows bs s)+signedProfile rs d.2+derivativeField rs d bs s

theorem cross_cost_factor (rs : Ramps) (d : Nat × Int) (bs : Charges) (s : Nat → Int) :
    patchCrossCost rs d bs s = s d.1*derivativeField rs d bs s := by
  induction bs with
  | nil => simp [patchCrossCost,derivativeField,derivativeRows,fieldRows]
  | cons e bs ih =>
    simp only [patchCrossCost,derivativeField,derivativeRows,fieldRows,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem sampled_patch_agrees (rs : Ramps) (bs : Charges) {s t : Nat → Int}
    (same : ∀ d ∈ bs, t d.1=s d.1) : energy (sampledPatch rs bs) t=energy (sampledPatch rs bs) s := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    rw [sampled_patch_cons,sampled_patch_cons,ih (fun r hr => same r (List.mem_cons_of_mem _ hr)),
      cross_cost_factor,cross_cost_factor,same d List.mem_cons_self]
    have cross : derivativeField rs d bs t=derivativeField rs d bs s := by
      apply field_agrees
      intro e he
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp he
      exact same f (List.mem_cons_of_mem _ hf)
    rw [cross]

theorem zero_head_update {d : Nat × Int} {bs : Charges} (away : d.1 ∉ bs.map Prod.fst)
    (s : Nat → Int) (x : Int) : ∀ e ∈ bs, updateSpin s d.1 x e.1=s e.1 := by
  intro e he
  have ne : e.1 ≠ d.1 := by
    intro eq
    exact away (eq ▸ List.mem_map_of_mem he)
  simp [updateSpin,ne]

theorem derivative_agrees (rs : Ramps) (d : Nat × Int) (bs : Charges) {s t : Nat → Int}
    (same : ∀ e ∈ bs, t e.1=s e.1) : derivativeField rs d bs t=derivativeField rs d bs s := by
  apply field_agrees
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact same r hr

theorem field_negate (bs : Charges) (s : Nat → Int) : fieldRows bs (fun i => -s i)= -fieldRows bs s := by
  induction bs with
  | nil => simp [fieldRows]
  | cons d bs ih =>
    simp only [fieldRows,List.map_cons,List.sum_cons,mul_neg] at ih ⊢
    omega

theorem sample_head_fit {rs : Ramps} {d : Nat × Int} {bs : Charges} (away : d.1 ∉ bs.map Prod.fst) :
    SampleFits rs (d::bs) ↔ SampleFits rs bs ∧ HeadFits rs d bs := by
  constructor
  · intro full
    have tail : SampleFits rs bs := by
      intro s valid
      let t := updateSpin s d.1 0
      have fit := full t (update_ternary valid (by simp [SpinValue]))
      rw [sampled_patch_cons,cross_cost_factor,
        sampled_patch_agrees rs bs (zero_head_update away s 0)] at fit
      have read : t d.1=0 := by simp [t,updateSpin]
      have same := field_agrees bs (zero_head_update away s 0)
      change fieldRows bs t=fieldRows bs s at same
      have field0 : fieldRows (d::bs) t=fieldRows bs s := by
        change d.2*t d.1+fieldRows bs t=_
        rw [read,same,mul_zero,zero_add]
      rw [field0,read] at fit
      simpa using fit
    refine ⟨tail,?_⟩
    intro s valid
    let t := updateSpin s d.1 1
    have fit := full t (update_ternary valid (by simp [SpinValue]))
    rw [sampled_patch_cons,cross_cost_factor,
      derivative_agrees rs d bs (zero_head_update away s 1),
      sampled_patch_agrees rs bs (zero_head_update away s 1),tail s valid] at fit
    have read : t d.1=1 := by simp [t,updateSpin]
    have same := field_agrees bs (zero_head_update away s 1)
    change fieldRows bs t=fieldRows bs s at same
    rw [show fieldRows (d::bs) t=d.2+fieldRows bs s by
      change d.2*t d.1+fieldRows bs t=_; rw [read,same,mul_one]] at fit
    rw [read] at fit
    linarith only [fit]
  · rintro ⟨tail,head⟩ s valid
    rw [sampled_patch_cons,cross_cost_factor,tail s valid]
    change _=signedProfile rs (d.2*s d.1+fieldRows bs s)
    rcases valid d.1 with h | h | h
    · let t := fun i => -s i
      have vt : Ternary t := by
        intro i
        rcases valid i with e | e | e <;> simp [t,e]
      have paid := head t vt
      rw [show fieldRows bs t= -fieldRows bs s from field_negate bs s,
        show derivativeField rs d bs t= -derivativeField rs d bs s from field_negate _ s] at paid
      rw [signed_profile_even] at paid
      rw [h,show d.2*(-1)+fieldRows bs s= -(d.2+ -fieldRows bs s) by ring,signed_profile_even]
      linarith only [paid]
    · rw [h]
      ring_nf
    · rw [h]
      have paid := head s valid
      simpa [add_comm,add_left_comm,add_assoc] using paid.symm

def ChainFits (rs : Ramps) : Charges → Prop
  | [] => True
  | d::bs => HeadFits rs d bs ∧ ChainFits rs bs

theorem chain_fit_exact (rs : Ramps) (bs : Charges) (unique : (bs.map Prod.fst).Nodup) :
    ChainFits rs bs ↔ SampleFits rs bs := by
  induction bs with
  | nil => simp [ChainFits,SampleFits,sampledPatch,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,energy,fieldRows,signedProfile,profile_zero]
  | cons d bs ih =>
    have u := List.nodup_cons.mp unique
    rw [ChainFits,ih u.2,sample_head_fit u.1,and_comm]

#print axioms sample_head_fit
#print axioms chain_fit_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

