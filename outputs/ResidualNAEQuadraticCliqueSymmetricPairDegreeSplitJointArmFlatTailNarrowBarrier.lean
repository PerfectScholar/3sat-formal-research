import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldQueryNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSubsetTagDefectNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def flatTailRamps (xs : List Nat) (T : Nat) : Ramps := [(subsetDefectRadius xs T,1)]

theorem flat_tail_sample_fit (xs : List Nat) (T : Nat) :
    SampleFits (flatTailRamps xs T) (subsetDefectRows xs T) := by
  let bs := subsetDefectRows xs T
  let rs := flatTailRamps xs T
  have bound : baseRadius bs ≤ subsetDefectRadius xs T := by unfold bs subsetDefectRadius; omega
  have zero : signedProfile rs (baseRadius bs:Int)=0 := by
    unfold rs flatTailRamps signedProfile profile rampValue
    simp [min_eq_left (by omega : 0≤(subsetDefectRadius xs T:Int)-(baseRadius bs:Int))]
  intro s valid
  rw [zero_patch_energy rs bs zero s,zero_below_radius rs zero (field_radius bs s valid)]

theorem flat_tail_point_query (xs : List Nat) (T : Nat) :
    (tagTarget xs T:Int)∈fieldValues ((subsetDefectRows xs T).map Prod.snd) ↔ SubsetTarget xs T := by
  rw [← tag_target_iff xs T]
  constructor
  · intro mem
    exact values_realized _ (subset_tag_labels_nodup (xs.sum+T+1) xs 0) mem
  · rintro ⟨s,valid,eq⟩
    rw [← eq]
    exact actual_field_values _ s valid

theorem flat_tail_head_midpoint_iff {rs : Ramps} {d : Nat×Int} {bs : Charges}
    (unique : ((d::bs).map Prod.fst).Nodup) (zero : signedProfile rs (baseRadius bs:Int)=0) :
    HeadFits rs d bs ↔ midpointCheck rs d.2 (baseRadius bs:Int)=true := by
  obtain ⟨away,rest⟩ := List.nodup_cons.mp unique
  have radius : fieldLimit (bs.map Prod.snd)=baseRadius bs := by
    simp [fieldLimit,baseRadius,List.map_map,Function.comp_def]
  constructor
  · intro head
    obtain ⟨s,valid,read⟩ := values_realized bs rest (limit_in_values (bs.map Prod.snd))
    rw [radius] at read
    let t := fun i => -s i
    have vt : Ternary t := by
      intro i
      rcases valid i with h | h | h <;> simp [t,h]
    have a := head s valid
    have b := head t vt
    have hfield : fieldRows bs t= -fieldRows bs s := field_negate bs s
    have hderiv : derivativeField rs d bs t= -derivativeField rs d bs s := field_negate _ s
    rw [hfield,hderiv,read,signed_profile_even,zero] at b
    rw [read,zero] at a
    apply beq_iff_eq.mpr
    rw [sub_eq_add_neg]
    omega
  · intro check
    have validcheck : pivotCheck (rs,d.2,bs.map Prod.snd)=true := by
      have z : squareNum rs (bs.map Prod.snd)=0 := by
        unfold squareNum
        rw [radius]
        simp [signedProfile,Int.natAbs_natCast] at zero
        simp [zero]
      by_cases empty : baseRadius bs=0
      · simp [pivotCheck,radius,empty]
      · simp [pivotCheck,radius,empty,z,check]
    have fit := (pivot_check_exact _).mp validcheck
    have full : SampleFits rs (d::bs) := fun s valid => pivot_sample_patch rs d bs fit s valid
    exact ((sample_head_fit away).mp full).2

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Ds := encList (encPair N I)
private abbrev R := encList (encPair N N)
private abbrev Q := encPair (encList N) N

def flatTailQueryRequest (xs : List Nat) (T : Nat) : Ramps × (Charges×Int) :=
  (flatTailRamps xs T,subsetDefectRows xs T,(tagTarget xs T:Int))

theorem flat_tail_query_request_poly :
    ComputableInPolyTime (fun p : List Nat×Nat => flatTailQueryRequest p.1 p.2)
      Q (encPair R (encPair Ds I)) := by
  let rs := cons' (subset_defect_radius_poly.prod (const (encOut := N) 1)) (const [])
  let t := intBin_natCast.comp tag_target_poly
  exact rs.prod (subset_defect_rows_poly.prod t)

theorem flat_tail_head_midpoint_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges =>
      midpointCheck p.1.1 p.1.2.2 (baseRadius p.2:Int))
      (encPair (encPair R (encPair N I)) Ds) encBool := by
  let Q := encPair (encPair R (encPair N I)) Ds
  let frame := fst (encPair R (encPair N I)) Ds
  let r := intBin_natCast.comp (base_radius_poly.comp (snd (encPair R (encPair N I)) Ds))
  let rs := frame.fst'
  let w := frame.snd'.snd'
  let lo := signed_profile_poly.comp (rs.prod (intBin_sub' w r))
  let hi := signed_profile_poly.comp (rs.prod (intBin_add' w r))
  let center := signed_profile_poly.comp (rs.prod w)
  exact beq (intBin_add' lo hi) (intBin_mul' (const 2) center)

#print axioms flat_tail_sample_fit
#print axioms flat_tail_point_query
#print axioms flat_tail_head_midpoint_iff
#print axioms flat_tail_query_request_poly
#print axioms flat_tail_head_midpoint_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

