import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullRun

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem sign_values_abs_bound (ws : List Int) {x : Int} (mem : x∈signValues ws) :
    x.natAbs ≤ fieldLimit ws := by
  induction ws generalizing x with
  | nil =>
    have eq : x=0 := by simpa [signValues] using mem
    simp [eq,fieldLimit]
  | cons w ws ih =>
    obtain ⟨y,ym,h⟩ := (sign_values_mem w ws x).mp mem
    have bound := ih ym
    change x.natAbs ≤ w.natAbs+fieldLimit ws
    rcases h with rfl | rfl
    · exact (Int.natAbs_add_le y w).trans (by omega)
    · have h := Int.natAbs_add_le y (-w)
      rw [Int.natAbs_neg,← sub_eq_add_neg] at h
      omega

theorem sign_hull_run_storage {rs : Ramps} {ws : List Int} {out : List SignHullSummary}
    (hit : signHullRun rs ws=some out) :
    out.length ≤ 4*rs.length+2 ∧
    ∀ h∈out,h.1.1.natAbs ≤ fieldLimit ws ∧ h.1.2.natAbs ≤ fieldLimit ws ∧
      ∀ xs,h.2=some xs → xs.length ≤ 2 ∧ ∀ x∈xs,x.natAbs ≤ fieldLimit ws := by
  obtain ⟨family,_,count⟩ := sign_hull_run_sound hit
  have cap := positive_sign_knots_length rs
  refine ⟨by omega,?_⟩
  intro h hm
  obtain ⟨Q,exactH,sub⟩ := family.1 h hm
  refine ⟨sign_values_abs_bound ws (sub _ exactH.1.1),sign_values_abs_bound ws (sub _ exactH.1.2.1),?_⟩
  intro xs eq
  have good := exactH.2
  rw [eq] at good
  exact ⟨good.2.1,fun x xm=>sign_values_abs_bound ws (sub x ((good.2.2 x).mp xm))⟩

theorem signed_profile_zero_below_positive_knots (rs : Ramps) (t : Nat)
    (bound : ∀ r∈rs,0<r.2 → t ≤ r.1) : signedProfile rs (t:Int)=0 := by
  induction rs with
  | nil => simp [signedProfile,profile]
  | cons r rs ih =>
    have tail := ih (fun d dm mass=>bound d (List.mem_cons_of_mem _ dm) mass)
    by_cases mass : 0<r.2
    · have le := bound r List.mem_cons_self mass
      have head : rampValue r.1 t=0 := by
        unfold rampValue
        exact min_eq_left (by omega)
      simpa [signedProfile,profile,head] using tail
    · have zero : r.2=0 := by omega
      simpa [signedProfile,profile,zero] using tail

theorem exists_zero_positive_ramp (rs : Ramps) (positive : ∃ r∈rs,0<r.2) :
    ∃ r∈rs,0<r.2 ∧ signedProfile rs (r.1:Int)=0 := by
  classical
  let ks := ((rs.filter fun r=>decide (0<r.2)).map Prod.fst).toFinset
  obtain ⟨r,mem,mass⟩ := positive
  have km : r.1∈ks := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,decide_eq_true_eq.mpr mass⟩,rfl⟩)
  let t := ks.min' ⟨r.1,km⟩
  have tm : t∈ks := Finset.min'_mem _ _
  obtain ⟨p,pm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp tm)
  obtain ⟨pr,ph⟩ := List.mem_filter.mp pm
  refine ⟨p,pr,decide_eq_true_eq.mp ph,?_⟩
  rw [eq]
  apply signed_profile_zero_below_positive_knots
  intro d dm pos
  have h : d.1∈ks := List.mem_toFinset.mpr (List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨dm,decide_eq_true_eq.mpr pos⟩,rfl⟩)
  exact Finset.min'_le _ _ h

#print axioms sign_hull_run_storage
#print axioms exists_zero_positive_ramp

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

