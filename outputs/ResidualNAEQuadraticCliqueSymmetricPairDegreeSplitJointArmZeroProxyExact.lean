import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroProxy

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

def singleSpin (u : Nat) (x : Int) : Nat → Int := fun v => if v=u then x else 0

theorem single_spin_ternary (u : Nat) {x : Int} (valid : SpinValue x) : Ternary (singleSpin u x) := by
  intro v
  by_cases h : v=u
  · simpa [singleSpin,h,SpinValue] using valid
  · simp [singleSpin,h]

theorem field_single_row {bs : Charges} {d : Nat × Int} (unique : (bs.map Prod.fst).Nodup)
    (mem : d ∈ bs) (x : Int) : fieldRows bs (singleSpin d.1 x)=d.2*x := by
  induction bs with
  | nil => simp at mem
  | cons e bs ih =>
    have nd := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | used
    · have tail : fieldRows bs (singleSpin d.1 x)=0 := by
        calc
          _ = fieldRows bs (fun _ => 0) := by
            apply field_agrees
            intro r hr
            have away : r.1 ≠ d.1 := by
              intro same
              exact nd.1 (same ▸ List.mem_map_of_mem hr)
            simp [singleSpin,away]
          _ = 0 := by simp [fieldRows]
      change d.2*singleSpin d.1 x d.1+fieldRows bs (singleSpin d.1 x)=_
      rw [tail]
      simp [singleSpin]
    · have away : e.1 ≠ d.1 := by
        intro same
        exact nd.1 (same.symm ▸ List.mem_map_of_mem used)
      change e.2*singleSpin d.1 x e.1+fieldRows bs (singleSpin d.1 x)=_
      rw [ih nd.2 used]
      simp [singleSpin,away]

theorem derivative_single_row (rs : Ramps) (d : Nat × Int) {bs : Charges} {e : Nat × Int}
    (unique : (bs.map Prod.fst).Nodup) (mem : e ∈ bs) (x : Int) :
    derivativeField rs d bs (singleSpin e.1 x)=patchPairValue rs d.2 e.2*x := by
  have names : ((derivativeRows rs d bs).map Prod.fst)=bs.map Prod.fst := by
    simp [derivativeRows,List.map_map,Function.comp_def]
  have nd : ((derivativeRows rs d bs).map Prod.fst).Nodup := by rwa [names]
  have h : (e.1,patchPairValue rs d.2 e.2) ∈ derivativeRows rs d bs := List.mem_map_of_mem mem
  exact field_single_row nd h x

theorem sample_fit_append_right {rs : Ramps} {as bs : Charges}
    (unique : ((as++bs).map Prod.fst).Nodup) (fit : SampleFits rs (as++bs)) :
    SampleFits rs bs := by
  induction as with
  | nil => exact fit
  | cons d as ih =>
    have nd := List.nodup_cons.mp unique
    exact ih nd.2 ((sample_head_fit nd.1).mp fit).1

theorem zero_samples_patch_zero {rs : Ramps} {zs : Charges} (unique : (zs.map Prod.fst).Nodup)
    (samples : ∀ d ∈ zs, signedProfile rs d.2=0) (fit : SampleFits rs zs) (s : Nat → Int) :
    energy (sampledPatch rs zs) s=0 := by
  induction zs with
  | nil => rfl
  | cons d zs ih =>
    have nd := List.nodup_cons.mp unique
    obtain ⟨tailFit,head⟩ := (sample_head_fit nd.1).mp fit
    have dz := samples d List.mem_cons_self
    have each (e : Nat × Int) (he : e ∈ zs) : patchPairValue rs d.2 e.2=0 := by
      have ez := samples e (List.mem_cons_of_mem _ he)
      have plus := head (singleSpin e.1 1) (single_spin_ternary e.1 (by simp [SpinValue]))
      have minus := head (singleSpin e.1 (-1)) (single_spin_ternary e.1 (by simp [SpinValue]))
      rw [field_single_row nd.2 he,derivative_single_row rs d nd.2 he] at plus minus
      simp only [mul_one,mul_neg_one,signed_profile_even,dz,ez,zero_add] at plus minus
      have a := signed_profile_nonpositive rs (d.2+e.2)
      have b := signed_profile_nonpositive rs (d.2+ -e.2)
      omega
    have cross : patchCrossCost rs d zs s=0 := by
      unfold patchCrossCost
      have eq : (zs.map fun e => patchPairValue rs d.2 e.2*s d.1*s e.1)=zs.map (fun _ => (0:Int)) := by
        apply List.map_congr_left
        intro e he
        simp [each e he]
      rw [eq]
      simp
    rw [sampled_patch_cons,dz,cross,ih nd.2 (fun e he => samples e (List.mem_cons_of_mem _ he)) tailFit]
    simp

theorem zero_radius_necessary {rs : Ramps} {zs : Charges} (unique : (zs.map Prod.fst).Nodup)
    (samples : ∀ d ∈ zs, signedProfile rs d.2=0) (fit : SampleFits rs zs) :
    signedProfile rs (baseRadius zs:Int)=0 := by
  have eq : fieldLimit (zs.map Prod.snd)=baseRadius zs := by
    simp [fieldLimit,baseRadius,List.map_map,Function.comp_def]
  obtain ⟨s,valid,attains⟩ := values_realized zs unique (limit_in_values (zs.map Prod.snd))
  have h := fit s valid
  rw [zero_samples_patch_zero unique samples fit s,attains,eq] at h
  exact h.symm

def mergeSpins (zs : Charges) (aligned s : Nat → Int) : Nat → Int :=
  fun i => if i ∈ zs.map Prod.fst then aligned i else s i

theorem merge_ternary (zs : Charges) {aligned s : Nat → Int} (ha : Ternary aligned) (hs : Ternary s) :
    Ternary (mergeSpins zs aligned s) := by
  intro i
  unfold mergeSpins
  split
  · exact ha i
  · exact hs i

def alignedCoefficient (rs : Ramps) (zs : Charges) (e : Nat × Int) (aligned : Nat → Int) : Int :=
  (zs.map fun d => patchPairValue rs d.2 e.2*aligned d.1).sum

theorem between_transpose (rs : Ramps) (zs core : Charges) (s : Nat → Int) :
    betweenCost rs zs core s=(core.map fun e => alignedCoefficient rs zs e s*s e.1).sum := by
  induction zs with
  | nil => simp [betweenCost,alignedCoefficient]
  | cons d zs ih =>
    have addRow (bs : Charges) :
        (bs.map fun e => (patchPairValue rs d.2 e.2*s d.1+alignedCoefficient rs zs e s)*s e.1).sum =
          patchCrossCost rs d bs s+(bs.map fun e => alignedCoefficient rs zs e s*s e.1).sum := by
      induction bs with
      | nil => rfl
      | cons e bs ih' =>
        simp only [List.map_cons,List.sum_cons,patchCrossCost] at ih' ⊢
        linarith only [ih']
    simp only [betweenCost,alignedCoefficient,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    exact (addRow core).symm

theorem merged_between (rs : Ramps) (zs core : Charges) (aligned s : Nat → Int)
    (apart : ∀ e ∈ core, e.1 ∉ zs.map Prod.fst) :
    betweenCost rs zs core (mergeSpins zs aligned s)=
      fieldRows (core.map fun e => (e.1,alignedCoefficient rs zs e aligned)) s := by
  rw [between_transpose]
  unfold fieldRows
  simp only [List.map_map,Function.comp_def]
  congr 1
  apply List.map_congr_left
  intro e he
  have coef : alignedCoefficient rs zs e (mergeSpins zs aligned s)=alignedCoefficient rs zs e aligned := by
    unfold alignedCoefficient
    congr 1
    apply List.map_congr_left
    intro d hd
    simp [mergeSpins,List.mem_map_of_mem hd]
  rw [coef]
  simp [mergeSpins,apart e he]

theorem zero_proxy_necessary {rs : Ramps} {zs core : Charges} {u : Nat}
    (unique : ((zs++core).map Prod.fst).Nodup) (samples : ∀ d ∈ zs, signedProfile rs d.2=0)
    (fresh : u ∉ core.map Prod.fst) (fit : SampleFits rs (zs++core)) :
    signedProfile rs (baseRadius zs:Int)=0 ∧ SampleFits rs ((u,(baseRadius zs:Int))::core) := by
  have both := unique
  rw [List.map_append,List.nodup_append] at both
  have apart : ∀ e ∈ core, e.1 ∉ zs.map Prod.fst := by
    intro e he hz
    exact both.2.2 _ hz _ (List.mem_map_of_mem he) rfl
  have coreFit := sample_fit_append_right unique fit
  have perm : (zs++core).Perm (core++zs) := List.perm_append_comm
  have otherUnique : ((core++zs).map Prod.fst).Nodup := (perm.map Prod.fst).nodup_iff.mp unique
  have zsFit := sample_fit_append_right otherUnique ((sample_fit_perm perm).mp fit)
  have zero := zero_radius_necessary both.1 samples zsFit
  refine ⟨zero,(sample_head_fit fresh).mpr ⟨coreFit,?_⟩⟩
  let r : Int := baseRadius zs
  have radiusEq : fieldLimit (zs.map Prod.snd)=baseRadius zs := by
    simp [fieldLimit,baseRadius,List.map_map,Function.comp_def]
  obtain ⟨aligned,ha,attains⟩ := values_realized zs both.1 (limit_in_values (zs.map Prod.snd))
  rw [radiusEq] at attains
  let coeffs : Charges := core.map fun e => (e.1,alignedCoefficient rs zs e aligned)
  have names : (coeffs.map Prod.fst)=core.map Prod.fst := by simp [coeffs,List.map_map,Function.comp_def]
  have nd : (coeffs.map Prod.fst).Nodup := by
    rw [names]
    exact both.2.1
  have relation (s : Nat → Int) (valid : Ternary s) :
      signedProfile rs (r+fieldRows core s)=signedProfile rs (fieldRows core s)+fieldRows coeffs s := by
    let t := mergeSpins zs aligned s
    have tt := merge_ternary zs ha valid
    have zeroAgreement : ∀ d ∈ zs, t d.1=aligned d.1 := by
      intro d hd
      simp [t,mergeSpins,List.mem_map_of_mem hd]
    have coreAgreement : ∀ d ∈ core, t d.1=s d.1 := by
      intro d hd
      simp [t,mergeSpins,apart d hd]
    have h := fit t tt
    rw [sampled_patch_append,zero_patch_energy rs zs zero t,merged_between rs zs core aligned s apart,
      sampled_patch_agrees rs core coreAgreement,coreFit s valid,field_rows_append,field_agrees zs zeroAgreement,
      field_agrees core coreAgreement,attains] at h
    change _=signedProfile rs (r+fieldRows core s) at h
    linarith only [h]
  have each (e : Nat × Int) (he : e ∈ core) :
      alignedCoefficient rs zs e aligned=patchPairValue rs r e.2 := by
    have member : (e.1,alignedCoefficient rs zs e aligned) ∈ coeffs := List.mem_map_of_mem he
    have h := relation (singleSpin e.1 1) (single_spin_ternary e.1 (by simp [SpinValue]))
    rw [field_single_row both.2.1 he,field_single_row nd member,mul_one,mul_one] at h
    unfold patchPairValue
    change signedProfile rs r=0 at zero
    rw [zero]
    omega
  intro s valid
  have equality : fieldRows coeffs s=derivativeField rs (u,r) core s := by
    unfold coeffs derivativeField derivativeRows
    congr 1
    apply List.map_congr_left
    intro e he
    rw [each e he]
  have h := relation s valid
  rw [equality] at h
  change signedProfile rs r=0 at zero
  change signedProfile rs (r+fieldRows core s)=signedProfile rs (fieldRows core s)+
    signedProfile rs r+derivativeField rs (u,r) core s
  rw [zero,add_zero]
  exact h

theorem zero_proxy_exact {rs : Ramps} {zs core : Charges} {u : Nat}
    (unique : ((zs++core).map Prod.fst).Nodup) (samples : ∀ d ∈ zs, signedProfile rs d.2=0)
    (positive : 0 < baseRadius zs) (fresh : u ∉ core.map Prod.fst) :
    SampleFits rs (zs++core) ↔
      signedProfile rs (baseRadius zs:Int)=0 ∧ SampleFits rs ((u,(baseRadius zs:Int))::core) := by
  constructor
  · exact zero_proxy_necessary unique samples fresh
  · rintro ⟨zero,proxy⟩
    rw [List.map_append,List.nodup_append] at unique
    exact zero_proxy_sufficient positive zero unique.2.1 fresh proxy

#print axioms field_single_row
#print axioms zero_radius_necessary
#print axioms zero_proxy_necessary
#print axioms zero_proxy_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

