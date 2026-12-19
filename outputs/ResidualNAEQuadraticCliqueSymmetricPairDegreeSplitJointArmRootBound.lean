import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmProfileNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open scoped BigOperators

set_option maxHeartbeats 3500000

def segmentIndex (rs : Ramps) (k : Nat) : Nat :=
  (rs.map fun r => if r.1 ≤ k then 1 else 0).sum

def prefixMoment (rs : Ramps) (k : Nat) : Nat :=
  (rs.map fun r => if r.1 ≤ k then r.1*r.2 else 0).sum

theorem segment_index_bound (rs : Ramps) (k : Nat) : segmentIndex rs k ≤ rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [segmentIndex,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    split <;> omega

theorem segment_index_mono (rs : Ramps) {a b : Nat} (ab : a ≤ b) :
    segmentIndex rs a ≤ segmentIndex rs b := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [segmentIndex,List.map_cons,List.sum_cons] at ih ⊢
    by_cases ha : r.1 ≤ a
    · have hb : r.1 ≤ b := by omega
      simp [ha,hb,ih]
    · simp [ha]
      omega

theorem same_segment (rs : Ramps) {a b : Nat} (ab : a ≤ b) (equal : segmentIndex rs a=segmentIndex rs b) :
    prefixMass rs a=prefixMass rs b ∧ prefixMoment rs a=prefixMoment rs b := by
  induction rs with
  | nil => exact ⟨rfl,rfl⟩
  | cons r rs ih =>
    have mono := segment_index_mono rs ab
    simp only [segmentIndex,List.map_cons,List.sum_cons] at equal mono
    simp only [prefixMass,prefixMoment,List.map_cons,List.sum_cons] at ih ⊢
    by_cases ha : r.1 ≤ a
    · have hb : r.1 ≤ b := by omega
      simp only [ha,hb,ite_true] at equal ⊢
      obtain ⟨hm,hp⟩ := ih (by unfold segmentIndex; omega)
      exact ⟨by rw [hm],by rw [hp]⟩
    · by_cases hb : r.1 ≤ b
      · simp [ha,hb] at equal
        omega
      · simp only [ha,hb,ite_false,zero_add] at equal ⊢
        exact ih equal

theorem profile_affine (rs : Ramps) (k : Nat) :
    profile rs k = (prefixMoment rs k:Int)-(prefixMass rs k:Int)*(k:Int) := by
  induction rs with
  | nil => simp [profile,prefixMoment,prefixMass]
  | cons r rs ih =>
    simp only [profile,prefixMoment,prefixMass,List.map_cons,List.sum_cons,Nat.cast_add] at ih ⊢
    by_cases h : r.1 ≤ k
    · simp only [h,ite_true,rampValue,min_eq_right (by omega : (r.1:Int)-(k:Int) ≤ 0),Nat.cast_mul] at ih ⊢
      linarith only [ih]
    · simp only [h,ite_false,rampValue,min_eq_left (by omega : 0 ≤ (r.1:Int)-(k:Int)),
        Nat.cast_zero,zero_add,mul_zero] at ih ⊢
      exact ih

def FitsSquare (rs : Ramps) (den num : Int) (k : Nat) : Prop :=
  den*profile rs k = -num*(k:Int)^2

theorem segment_pair_slope {rs : Ramps} {den num : Int} {a b : Nat} (ab : a < b)
    (equal : segmentIndex rs a=segmentIndex rs b) (ha : FitsSquare rs den num a) (hb : FitsSquare rs den num b) :
    den*(prefixMass rs a:Int)=num*((a:Int)+(b:Int)) := by
  obtain ⟨mass,moment⟩ := same_segment rs (le_of_lt ab) equal
  unfold FitsSquare at ha hb
  rw [profile_affine] at ha hb
  rw [← mass,← moment] at hb
  have e : (den*(prefixMass rs a:Int)-num*((a:Int)+(b:Int)))*((b:Int)-(a:Int)) = 0 := by
    linear_combination ha-hb
  have nz : (b:Int)-(a:Int) ≠ 0 := by omega
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right nz)

theorem segment_three_impossible {rs : Ramps} {den num : Int} (positive : 0 < num)
    {a b c : Nat} (ab : a < b) (bc : b < c)
    (eab : segmentIndex rs a=segmentIndex rs b) (eac : segmentIndex rs a=segmentIndex rs c)
    (ha : FitsSquare rs den num a) (hb : FitsSquare rs den num b) (hc : FitsSquare rs den num c) :
    False := by
  have x := segment_pair_slope ab eab ha hb
  have y := segment_pair_slope (show a<c by omega) eac ha hc
  have eq : num*((c:Int)-(b:Int))=0 := by linear_combination x-y
  exact (ne_of_gt (mul_pos positive (by omega : 0 < (c:Int)-(b:Int)))) eq

theorem root_fiber_bound {rs : Ramps} {den num : Int} (positive : 0 < num) {ks : Finset Nat}
    (fits : ∀ k ∈ ks, FitsSquare rs den num k) (i : Nat) :
    (ks.filter (fun k => segmentIndex rs k=i)).card ≤ 2 := by
  by_contra! big
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := Finset.two_lt_card.mp big
  obtain ⟨aMem,aSeg⟩ := Finset.mem_filter.mp ha
  obtain ⟨bMem,bSeg⟩ := Finset.mem_filter.mp hb
  obtain ⟨cMem,cSeg⟩ := Finset.mem_filter.mp hc
  have reject {x y z : Nat} (hx : x ∈ ks) (hy : y ∈ ks) (hz : z ∈ ks)
      (sx : segmentIndex rs x=i) (sy : segmentIndex rs y=i) (sz : segmentIndex rs z=i)
      (xy : x<y) (yz : y<z) : False :=
    segment_three_impossible positive xy yz (sx.trans sy.symm) (sx.trans sz.symm)
      (fits _ hx) (fits _ hy) (fits _ hz)
  by_cases x : a<b
  · by_cases y : b<c
    · exact reject aMem bMem cMem aSeg bSeg cSeg x y
    · by_cases z : a<c
      · exact reject aMem cMem bMem aSeg cSeg bSeg z (by omega)
      · exact reject cMem aMem bMem cSeg aSeg bSeg (by omega) x
  · by_cases y : a<c
    · exact reject bMem aMem cMem bSeg aSeg cSeg (by omega) y
    · by_cases z : b<c
      · exact reject bMem cMem aMem bSeg cSeg aSeg z (by omega)
      · exact reject cMem bMem aMem cSeg bSeg aSeg (by omega) (by omega)

theorem square_root_count {rs : Ramps} {den num : Int} (positive : 0 < num) {ks : Finset Nat}
    (fits : ∀ k ∈ ks, FitsSquare rs den num k) : ks.card ≤ 2*(rs.length+1) := by
  have mapped : ∀ k ∈ ks, segmentIndex rs k ∈ Finset.range (rs.length+1) := by
    intro k _
    exact Finset.mem_range.mpr (by have h := segment_index_bound rs k; omega)
  rw [Finset.card_eq_sum_card_fiberwise mapped]
  calc
    _ ≤ ∑ _i ∈ Finset.range (rs.length+1), 2 := Finset.sum_le_sum (fun i _ => root_fiber_bound positive fits i)
    _ = 2*(rs.length+1) := by simp [Nat.mul_comm]

#print axioms profile_affine
#print axioms segment_three_impossible
#print axioms square_root_count

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

