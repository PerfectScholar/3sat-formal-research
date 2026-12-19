import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmDerivativePacked

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective TwoArmObjective

set_option maxHeartbeats 3500000

theorem patch_pair_symmetric (rs : Ramps) (a b : Int) : patchPairValue rs a b=patchPairValue rs b a := by
  unfold patchPairValue
  rw [add_comm a b]
  ring

theorem patch_cross_append (rs : Ramps) (d : Nat × Int) (as bs : Charges) (s : Nat → Int) :
    patchCrossCost rs d (as++bs) s=patchCrossCost rs d as s+patchCrossCost rs d bs s := by
  simp [patchCrossCost,List.map_append,List.sum_append]

def betweenCost (rs : Ramps) (as bs : Charges) (s : Nat → Int) : Int :=
  (as.map fun d => patchCrossCost rs d bs s).sum

theorem sampled_patch_append (rs : Ramps) (as bs : Charges) (s : Nat → Int) :
    energy (sampledPatch rs (as++bs)) s=
      energy (sampledPatch rs as) s+betweenCost rs as bs s+energy (sampledPatch rs bs) s := by
  induction as with
  | nil =>
    simp [sampledPatch,betweenCost,energy,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.pairs,
      CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons d as ih =>
    simp only [List.cons_append,sampled_patch_cons,patch_cross_append,betweenCost,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [ih]

theorem sampled_patch_perm (rs : Ramps) {as bs : Charges} (perm : as.Perm bs) (s : Nat → Int) :
    energy (sampledPatch rs as) s=energy (sampledPatch rs bs) s := by
  induction perm with
  | nil => rfl
  | cons d perm ih =>
    rw [sampled_patch_cons,sampled_patch_cons,ih]
    have eq : patchCrossCost rs d _ s=patchCrossCost rs d _ s :=
      (perm.map (fun e : Nat × Int => patchPairValue rs d.2 e.2*s d.1*s e.1)).sum_eq
    rw [eq]
  | swap d e bs =>
    simp only [sampled_patch_cons,patchCrossCost,List.map_cons,List.sum_cons]
    rw [patch_pair_symmetric rs d.2 e.2]
    ring
  | trans _ _ ih ih' => exact ih.trans ih'

theorem field_rows_perm {as bs : Charges} (perm : as.Perm bs) (s : Nat → Int) :
    fieldRows as s=fieldRows bs s :=
  (perm.map (fun d : Nat × Int => d.2*s d.1)).sum_eq

theorem sample_fit_perm {rs : Ramps} {as bs : Charges} (perm : as.Perm bs) :
    SampleFits rs as ↔ SampleFits rs bs := by
  constructor
  · intro fit s valid
    rw [← sampled_patch_perm rs perm s,← field_rows_perm perm s]
    exact fit s valid
  · intro fit s valid
    rw [sampled_patch_perm rs perm s,field_rows_perm perm s]
    exact fit s valid

theorem field_rows_append (as bs : Charges) (s : Nat → Int) :
    fieldRows (as++bs) s=fieldRows as s+fieldRows bs s := by
  simp [fieldRows,List.map_append,List.sum_append]

theorem signed_profile_nonpositive (rs : Ramps) (x : Int) : signedProfile rs x ≤ 0 :=
  profile_nonpositive rs x.natAbs

theorem zero_below_radius (rs : Ramps) {r : Nat} (zero : signedProfile rs (r:Int)=0)
    {x : Int} (small : x.natAbs ≤ r) : signedProfile rs x=0 := by
  have upper := profile_nonpositive rs x.natAbs
  have lower := profile_antitone rs small
  simp only [signedProfile,Int.natAbs_natCast] at zero ⊢
  omega

theorem row_weight_bound (bs : Charges) {d : Nat × Int} (hd : d ∈ bs) : d.2.natAbs ≤ baseRadius bs := by
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hd)

theorem zero_patch_energy (rs : Ramps) (bs : Charges) (zero : signedProfile rs (baseRadius bs:Int)=0) (s : Nat → Int) :
    energy (sampledPatch rs bs) s=0 := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have rad : baseRadius (d::bs)=d.2.natAbs+baseRadius bs := rfl
    have tail := zero_below_radius rs zero (x:=(baseRadius bs:Int)) (by simp only [Int.natAbs_natCast]; omega)
    have head := zero_below_radius rs zero (x:=d.2) (by omega)
    have each (e : Nat × Int) (he : e ∈ bs) : patchPairValue rs d.2 e.2=0 := by
      have bound := row_weight_bound bs he
      have small : (d.2+e.2).natAbs ≤ baseRadius (d::bs) := by
        have tri := Int.natAbs_add_le d.2 e.2
        omega
      have sum := zero_below_radius rs zero small
      have one := zero_below_radius rs tail bound
      simp [patchPairValue,sum,head,one]
    have cross : patchCrossCost rs d bs s=0 := by
      unfold patchCrossCost
      have eq : (bs.map fun e => patchPairValue rs d.2 e.2*s d.1*s e.1)=bs.map (fun _ => (0:Int)) := by
        apply List.map_congr_left
        intro e he
        simp [each e he]
      rw [eq]
      simp
    rw [sampled_patch_cons,ih tail,head,cross]
    simp

theorem proxy_head_midpoint {rs : Ramps} {core : Charges} {u : Nat} {r : Nat}
    (zero : signedProfile rs (r:Int)=0)
    (head : HeadFits rs (u,(r:Int)) core) (s : Nat → Int) (valid : Ternary s) :
    signedProfile rs (fieldRows core s-(r:Int))+signedProfile rs (fieldRows core s+(r:Int))=
      2*signedProfile rs (fieldRows core s) := by
  let t := fun i => -s i
  have vt : Ternary t := by intro i; rcases valid i with h | h | h <;> simp [t,h]
  have plus := head s valid
  have minus := head t vt
  change signedProfile rs ((r:Int)+fieldRows core s)=
    signedProfile rs (fieldRows core s)+signedProfile rs (r:Int)+derivativeField rs (u,(r:Int)) core s at plus
  rw [show fieldRows core t= -fieldRows core s from field_negate core s,
    show derivativeField rs (u,(r:Int)) core t= -derivativeField rs (u,(r:Int)) core s from field_negate _ s] at minus
  change signedProfile rs ((r:Int)+ -fieldRows core s)=_ at minus
  rw [signed_profile_even] at minus
  rw [show (r:Int)+ -fieldRows core s= -(fieldRows core s-(r:Int)) by ring,signed_profile_even] at minus
  rw [zero] at plus minus
  rw [add_comm (fieldRows core s) (r:Int)]
  linarith only [plus,minus]

theorem zero_cross_scale {rs : Ramps} {zs core : Charges} {u : Nat}
    (zero : signedProfile rs (baseRadius zs:Int)=0)
    (head : HeadFits rs (u,(baseRadius zs:Int)) core) (unique : (core.map Prod.fst).Nodup)
    (d e : Nat × Int) (hd : d ∈ zs) (he : e ∈ core) :
    (baseRadius zs:Int)*patchPairValue rs d.2 e.2 =
      d.2*patchPairValue rs (baseRadius zs:Int) e.2 := by
  let r : Int := baseRadius zs
  have dw := row_weight_bound zs hd
  have lohi : -r ≤ d.2 ∧ d.2 ≤ r := by
    change -((baseRadius zs:Int)) ≤ d.2 ∧ d.2 ≤ (baseRadius zs:Int)
    rw [← abs_le,← Int.natCast_natAbs]
    exact_mod_cast dw
  have dz := zero_below_radius rs zero dw
  obtain ⟨s,valid,field⟩ := values_realized core unique (weight_in_field_values (List.mem_map_of_mem he))
  have mid := proxy_head_midpoint zero head s valid
  rw [field] at mid
  have line := midpoint_linear rs e.2 r d.2 lohi.1 lohi.2 mid
  unfold patchPairValue
  change signedProfile rs r=0 at zero
  rw [dz,zero,add_comm d.2 e.2,add_comm r e.2]
  linarith only [line]

theorem between_zero_scale {rs : Ramps} {zs core : Charges} {u : Nat}
    (zero : signedProfile rs (baseRadius zs:Int)=0)
    (head : HeadFits rs (u,(baseRadius zs:Int)) core) (unique : (core.map Prod.fst).Nodup) (s : Nat → Int) :
    (baseRadius zs:Int)*betweenCost rs zs core s =
      fieldRows zs s*derivativeField rs (u,(baseRadius zs:Int)) core s := by
  let r : Int := baseRadius zs
  let p : Nat × Int := (u,r)
  have one (d : Nat × Int) (hd : d ∈ zs) :
      r*patchCrossCost rs d core s=d.2*s d.1*derivativeField rs p core s := by
    have each := fun e he => zero_cross_scale zero head unique d e hd he
    have sum (bs : Charges) (sub : ∀ e ∈ bs, e ∈ core) :
        r*patchCrossCost rs d bs s=d.2*s d.1*derivativeField rs p bs s := by
      induction bs with
      | nil => simp [patchCrossCost,derivativeField,derivativeRows,fieldRows]
      | cons e bs ih =>
        have mixed := each e (sub e List.mem_cons_self)
        have rest := ih (fun a ha => sub a (List.mem_cons_of_mem _ ha))
        change r*patchPairValue rs d.2 e.2=d.2*patchPairValue rs p.2 e.2 at mixed
        simp only [patchCrossCost,derivativeField,derivativeRows,fieldRows,List.map_cons,List.sum_cons] at rest ⊢
        linear_combination (s d.1*s e.1)*mixed+rest
    exact sum core (fun _ h => h)
  have sum (as : Charges) (sub : ∀ d ∈ as, d ∈ zs) :
      r*betweenCost rs as core s=fieldRows as s*derivativeField rs p core s := by
    induction as with
    | nil => simp [betweenCost,fieldRows]
    | cons d as ih =>
      have h := one d (sub d List.mem_cons_self)
      have rest := ih (fun e he => sub e (List.mem_cons_of_mem _ he))
      simp only [betweenCost,fieldRows,List.map_cons,List.sum_cons] at rest ⊢
      linarith only [h,rest]
  exact sum zs (fun _ h => h)

theorem zero_proxy_sufficient {rs : Ramps} {zs core : Charges} {u : Nat}
    (positive : 0 < baseRadius zs) (zero : signedProfile rs (baseRadius zs:Int)=0)
    (unique : (core.map Prod.fst).Nodup) (fresh : u ∉ core.map Prod.fst)
    (proxyFit : SampleFits rs ((u,(baseRadius zs:Int))::core)) :
    SampleFits rs (zs++core) := by
  obtain ⟨coreFit,head⟩ := (sample_head_fit fresh).mp proxyFit
  intro s valid
  let r : Int := baseRadius zs
  let h := fieldRows core s
  let z := fieldRows zs s
  have rad : z.natAbs ≤ baseRadius zs := field_radius zs s valid
  have absBound : |z| ≤ r := by
    change |z| ≤ (baseRadius zs:Int)
    rw [← Int.natCast_natAbs]
    exact_mod_cast rad
  rw [abs_le] at absBound
  have mid := proxy_head_midpoint zero head s valid
  have line := midpoint_linear rs h r z absBound.1 absBound.2 mid
  have plus := head s valid
  change signedProfile rs (r+h)=signedProfile rs h+signedProfile rs r+
    derivativeField rs (u,r) core s at plus
  change signedProfile rs r=0 at zero
  rw [zero,add_zero,add_comm r h] at plus
  rw [plus] at line
  have cross := between_zero_scale zero head unique s
  rw [sampled_patch_append,zero_patch_energy rs zs zero s,coreFit s valid,field_rows_append]
  change 0+betweenCost rs zs core s+signedProfile rs h=signedProfile rs (z+h)
  rw [add_comm z h]
  apply mul_left_cancel₀ (show r≠0 by
    change (baseRadius zs:Int)≠0
    exact_mod_cast (Nat.ne_of_gt positive))
  change r*betweenCost rs zs core s=_ at cross
  linarith only [line,cross]

#print axioms sample_fit_perm
#print axioms zero_cross_scale
#print axioms zero_proxy_sufficient

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

