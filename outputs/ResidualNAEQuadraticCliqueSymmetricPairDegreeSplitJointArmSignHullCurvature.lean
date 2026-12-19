import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFieldBound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadAffineInterval

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def PositiveHullUnbroken (rs : Ramps) (lo hi : Int) : Prop :=
  ∀ r∈rs,0<r.2  →  ¬(lo< -(r.1:Int) ∧ -(r.1:Int)<hi) ∧ ¬(lo<(r.1:Int) ∧ (r.1:Int)<hi)

theorem signed_ramp_strict_at_knot (t : Nat) {x y z : Int} (xy : x<y) (yz : y<z)
    (cross : (x< -(t:Int) ∧ -(t:Int)<z) ∨ (x<(t:Int) ∧ (t:Int)<z)) :
    (z-y)*rampValue t x.natAbs+(y-x)*rampValue t z.natAbs < (z-x)*rampValue t y.natAbs := by
  let f := fun h : Int => rampValue t h.natAbs
  have nonpos (h : Int) : f h ≤ 0 := by dsimp [f]; rw [signed_ramp_min]; exact min_le_left ..
  have up1 (h : Int) : f h ≤ (t:Int)-h := by dsimp [f]; rw [signed_ramp_min]; exact (min_le_right ..).trans (min_le_left ..)
  have up2 (h : Int) : f h ≤ (t:Int)+h := by dsimp [f]; rw [signed_ramp_min]; exact (min_le_right ..).trans (min_le_right ..)
  have strict (a b : Int) (major : ∀ h,f h ≤ a*h+b) (atY : f y=a*y+b)
      (endStrict : f x<a*x+b ∨ f z<a*z+b) :
      (z-y)*f x+(y-x)*f z<(z-x)*f y := by
    calc
      _ < (z-y)*(a*x+b)+(y-x)*(a*z+b) := by
        rcases endStrict with hx | hz
        · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx (by omega))
            (mul_le_mul_of_nonneg_left (major z) (by omega))
        · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (major x) (by omega))
            (mul_lt_mul_of_pos_left hz (by omega))
      _ = _ := by rw [atY]; ring
  by_cases left : y ≤  -(t:Int)
  · apply strict 1 (t:Int)
    · intro h
      simpa [add_comm] using up2 h
    · simpa [f,add_comm] using ramp_signed_left t y left
    · right
      have nz := nonpos z
      rcases cross with h | h <;> omega
  · by_cases right : (t:Int) ≤ y
    · apply strict (-1) (t:Int)
      · intro h
        simpa [sub_eq_add_neg,add_comm] using up1 h
      · simpa [f,sub_eq_add_neg,add_comm] using ramp_signed_right t y right
      · left
        have nz := nonpos x
        rcases cross with h | h <;> omega
    · apply strict 0 0
      · simpa using nonpos
      · simpa [f] using ramp_signed_middle t y (by omega) (by omega)
      · rcases cross with h | h
        · left
          have hx := up2 x
          simp only [zero_mul,zero_add]
          omega
        · right
          have hz := up1 z
          simp only [zero_mul,zero_add]
          omega

theorem signed_profile_strict_at_knot {rs : Ramps} {r : Ramp} (mem : r∈rs) (mass : 0<r.2)
    {x y z : Int} (xy : x<y) (yz : y<z)
    (cross : (x< -(r.1:Int) ∧ -(r.1:Int)<z) ∨ (x<(r.1:Int) ∧ (r.1:Int)<z)) :
    (z-y)*signedProfile rs x+(y-x)*signedProfile rs z < (z-x)*signedProfile rs y := by
  induction rs with
  | nil => contradiction
  | cons d rs ih =>
    rcases List.mem_cons.mp mem with rfl | mem
    · have head := mul_lt_mul_of_pos_left (signed_ramp_strict_at_knot r.1 xy yz cross)
        (show 0<(r.2:Int) by omega)
      have tail := signed_profile_concave rs xy.le yz.le
      simp only [signedProfile,profile,List.map_cons,List.sum_cons] at tail ⊢
      linarith only [head,tail]
    · have head := mul_le_mul_of_nonneg_left (signed_ramp_concave d.1 xy.le yz.le)
        (show 0 ≤ (d.2:Int) by omega)
      have tail := ih mem
      simp only [signedProfile,profile,List.map_cons,List.sum_cons] at tail ⊢
      linarith only [head,tail]

theorem chord_equality_unbroken {rs : Ramps} {x y z : Int} (xy : x<y) (yz : y<z)
    (eq : (z-x)*signedProfile rs y=(z-y)*signedProfile rs x+(y-x)*signedProfile rs z) :
    PositiveHullUnbroken rs x z := by
  intro r mem mass
  constructor <;> intro cross
  · have strict := signed_profile_strict_at_knot mem mass xy yz (Or.inl cross)
    omega
  · have strict := signed_profile_strict_at_knot mem mass xy yz (Or.inr cross)
    omega

theorem positive_hull_interpolation {rs : Ramps} {x y z : Int} (xy : x ≤ y) (yz : y ≤ z)
    (unbroken : PositiveHullUnbroken rs x z) :
    (z-x)*signedProfile rs y=(z-y)*signedProfile rs x+(y-x)*signedProfile rs z := by
  induction rs with
  | nil => simp [signedProfile,profile]
  | cons r rs ih =>
    have tail := ih (fun d dm mass=>unbroken d (List.mem_cons_of_mem _ dm) mass)
    by_cases mass : 0<r.2
    · obtain ⟨neg,pos⟩ := unbroken r List.mem_cons_self mass
      have head := ramp_between_knots r.1 x z y xy yz neg pos
      simp only [signedProfile,profile,List.map_cons,List.sum_cons] at tail ⊢
      linear_combination (r.2:Int)*head+tail
    · have zero : r.2=0 := by omega
      simpa [signedProfile,profile,zero] using tail

def signFieldMid (x y : Int) : Int := (x+y)/2

def signFieldDiff (x y : Int) : Int := (x-y)/2

theorem sign_field_pair_identity {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {x y : Int} (hx : x∈signValues (bs.map Prod.snd)) (hy : y∈signValues (bs.map Prod.snd)) :
    2*signFieldMid x y=x+y ∧ 2*signFieldDiff x y=x-y ∧
      signedProfile rs x+signedProfile rs y=
        2*signedProfile rs (signFieldMid x y)+2*signedProfile rs (signFieldDiff x y) := by
  obtain ⟨s,hs,readS⟩ := sign_values_realized bs unique hx
  obtain ⟨t,ht,readT⟩ := sign_values_realized bs unique hy
  obtain ⟨a,b⟩ := sign_decompose hs ht
  obtain ⟨mv,dv⟩ := midpoint_ternary (t:=t) hs
  let m := fieldRows bs (midSpin s t)
  let d := fieldRows bs (diffSpin s t)
  have sEq : x=m+d := by rw [← readS]; conv_lhs => rw [a]; exact field_add_spin ..
  have tEq : y=m-d := by rw [← readT]; conv_lhs => rw [b]; exact field_sub_spin ..
  have meq : signFieldMid x y=m := by unfold signFieldMid; omega
  have deq : signFieldDiff x y=d := by unfold signFieldDiff; omega
  have para := energy_parallelogram (sampledPatch rs bs) (midSpin s t) (diffSpin s t)
  rw [← a,← b,fit s (sign_ternary hs),fit t (sign_ternary ht),fit _ mv,fit _ dv,readS,readT] at para
  rw [meq,deq]
  exact ⟨by omega,by omega,para⟩

theorem sign_near_unbroken {rs : Ramps} {bs : Charges} {radius : Nat}
    (zero : signedProfile rs (radius:Int)=0)
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {x y : Int} (hx : x∈signValues (bs.map Prod.snd)) (hy : y∈signValues (bs.map Prod.snd))
    (order : x ≤ y) (near : (x-y).natAbs ≤ 2*radius) :
    PositiveHullUnbroken rs x y := by
  by_cases same : x=y
  · subst y
    intro r hr mass
    omega
  · obtain ⟨m,d,id⟩ := sign_field_pair_identity unique fit hx hy
    have diffBound : (signFieldDiff x y).natAbs ≤ radius := by omega
    have z := zero_below_radius rs zero diffBound
    have low : x<signFieldMid x y := by omega
    have high : signFieldMid x y<y := by omega
    apply chord_equality_unbroken low high
    rw [z] at id
    have l : y-signFieldMid x y=signFieldMid x y-x := by omega
    have w : y-x=2*(signFieldMid x y-x) := by omega
    rw [l,w]
    linear_combination -(signFieldMid x y-x)*id

theorem sign_unbroken_close {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {x y : Int} (hx : x∈signValues (bs.map Prod.snd)) (hy : y∈signValues (bs.map Prod.snd))
    (order : x ≤ y) (unbroken : PositiveHullUnbroken rs x y) :
    (x-y).natAbs ≤ 2*r.1 := by
  by_cases same : x=y
  · simp [same]
  · obtain ⟨m,d,id⟩ := sign_field_pair_identity unique fit hx hy
    have line := positive_hull_interpolation (show x ≤ signFieldMid x y by omega) (show signFieldMid x y ≤ y by omega) unbroken
    have l : y-signFieldMid x y=signFieldMid x y-x := by omega
    have w : y-x=2*(signFieldMid x y-x) := by omega
    rw [l,w] at line
    have h : (signFieldMid x y-x)*(2*signedProfile rs (signFieldMid x y)-signedProfile rs x-signedProfile rs y)=0 := by
      linear_combination line
    have n : signFieldMid x y-x≠0 := by omega
    have eq := (mul_eq_zero.mp h).resolve_left n
    have dz : signedProfile rs (signFieldDiff x y)=0 := by omega
    have bound := profile_zero_abs_bound hr mass dz
    omega

#print axioms signed_profile_strict_at_knot
#print axioms chord_equality_unbroken
#print axioms sign_field_pair_identity
#print axioms sign_near_unbroken
#print axioms sign_unbroken_close

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

