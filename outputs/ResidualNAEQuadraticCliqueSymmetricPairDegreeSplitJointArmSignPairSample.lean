import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairMoment

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def signPairSampleCheck (rs : Ramps) (bs : Charges) : Bool :=
  if rs.all (fun r=>r.2==0) then true
  else match signHullRun rs (bs.map Prod.snd) with
    | none=>false
    | some hs=>(signPairStates hs).all (signPairComponentCheck rs bs)

theorem zero_mass_profile_fit {rs : Ramps} (zero : ∀ r∈rs,r.2=0) (bs : Charges) :
    SampleFits rs bs := by
  have all (t : Nat) : signedProfile rs (t:Int)=0 :=
    signed_profile_zero_below_positive_knots rs t (fun r rm pos=>by have z:=zero r rm; omega)
  intro s valid
  have energyZero := zero_patch_energy rs bs (all (baseRadius bs)) s
  rw [energyZero]
  have eq := all (fieldRows bs s).natAbs
  simp only [signedProfile,Int.natAbs_natCast] at eq ⊢
  exact eq.symm

theorem sign_pair_sample_core_sound {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup)
    (hit : signHullRun rs (bs.map Prod.snd)=some hs)
    (passed : (signPairStates hs).all (signPairComponentCheck rs bs)=true) :
    SampleFits rs bs := by
  intro s valid
  obtain ⟨a,b,ha,hb,mid⟩ := ternary_spin_as_sign_mid s valid
  obtain ⟨t,tm,same⟩ := labeled_sign_pairs_realize bs unique (a,b) ⟨ha,hb⟩
  have tv := labeled_sign_pairs_valid tm
  obtain ⟨k,km,key⟩ := sign_pair_key_exists hit t tv
  let u := midSpin t.1 t.2
  have picked : u∈signPairSelectedSpins rs bs [] k :=
    sign_pair_selected_mem.mpr ⟨t,tm,key,rfl⟩
  have h := List.all_eq_true.mp passed k km
  simp only [signPairComponentCheck,Bool.and_eq_true] at h
  have hull := (positive_hull_check_exact _ _ _).mp h.1
  have fit := (sign_pair_component_moment unique hit hull).mp h.2 u picked
  have agrees (d : Nat×Int) (dm : d∈bs) : u d.1=s d.1 := by
    have h := same d dm
    rw [← mid]
    change midSpin t.1 t.2 d.1=midSpin a b d.1
    unfold midSpin
    rw [h.1,h.2]
  rw [sampled_patch_agrees rs _ agrees,field_agrees _ agrees] at fit
  exact fit

theorem sign_pair_sample_core_complete {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup)
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) (fit : SampleFits rs bs) :
    (signPairStates hs).all (signPairComponentCheck rs bs)=true := by
  apply List.all_eq_true.mpr
  intro k km
  obtain ⟨am,bm⟩ := sign_pair_states_mem.mp km
  have hull : PositiveHullUnbroken rs (signPairRange k).1 (signPairRange k).2 :=
    sign_hull_run_product_affine unique fit hit am bm
  simp only [signPairComponentCheck,Bool.and_eq_true]
  refine ⟨(positive_hull_check_exact _ _ _).mpr hull,?_⟩
  apply (sign_pair_component_moment unique hit hull).mpr
  intro s mem
  exact fit s (sign_pair_selected_valid mem)

theorem sign_pair_sample_exact {rs : Ramps} {bs : Charges} (unique : (bs.map Prod.fst).Nodup) :
    signPairSampleCheck rs bs=true↔SampleFits rs bs := by
  by_cases zero : rs.all (fun r=>r.2==0)=true
  · have all : ∀ r∈rs,r.2=0 := fun r rm=>beq_iff_eq.mp (List.all_eq_true.mp zero r rm)
    exact ⟨fun _=>zero_mass_profile_fit all bs,fun _=>by simp [signPairSampleCheck,zero]⟩
  · have pos : ∃ r∈rs,0<r.2 := by
      by_contra h
      push Not at h
      apply zero
      exact List.all_eq_true.mpr (fun r rm=>beq_iff_eq.mpr (by have z:=h r rm; omega))
    constructor
    · intro passed
      cases hit : signHullRun rs (bs.map Prod.snd) with
      | none => simp [signPairSampleCheck,zero,hit] at passed
      | some hs =>
        exact sign_pair_sample_core_sound unique hit (by simpa [signPairSampleCheck,zero,hit] using passed)
    · intro fit
      obtain ⟨r,rm,mass,flat⟩ := exists_zero_positive_ramp rs pos
      obtain ⟨hs,hit⟩ := sign_hull_run_complete rm mass flat unique fit
      have pass := sign_pair_sample_core_complete unique hit fit
      simp [signPairSampleCheck,zero,hit,pass]

#print axioms zero_mass_profile_fit
#print axioms sign_pair_sample_core_sound
#print axioms sign_pair_sample_core_complete
#print axioms sign_pair_sample_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

