import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmReachableNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open scoped BigOperators

set_option maxHeartbeats 3500000

def signedProfile (rs : Ramps) (h : Int) : Int := profile rs h.natAbs

theorem signed_profile_even (rs : Ramps) (h : Int) : signedProfile rs (-h)=signedProfile rs h := by
  simp [signedProfile,Int.natAbs_neg]

theorem signed_ramp_min (t : Nat) (h : Int) :
    rampValue t h.natAbs = min 0 (min ((t:Int)-h) ((t:Int)+h)) := by
  unfold rampValue
  rw [Int.natCast_natAbs]
  by_cases pos : 0 ≤ h
  · rw [abs_of_nonneg pos,min_eq_left (by omega : (t:Int)-h ≤ (t:Int)+h)]
  · rw [abs_of_nonpos (by omega : h ≤ 0),min_eq_right (by omega : (t:Int)+h ≤ (t:Int)-h)]
    ring_nf

theorem signed_ramp_concave (t : Nat) {x y z : Int} (xy : x ≤ y) (yz : y ≤ z) :
    (z-y)*rampValue t x.natAbs+(y-x)*rampValue t z.natAbs ≤ (z-x)*rampValue t y.natAbs := by
  rw [signed_ramp_min t x,signed_ramp_min t z,signed_ramp_min t y]
  let f := fun h : Int => min 0 (min ((t:Int)-h) ((t:Int)+h))
  have nonpos (h : Int) : f h ≤ 0 := min_le_left ..
  have up1 (h : Int) : f h ≤ (t:Int)-h := (min_le_right ..).trans (min_le_left ..)
  have up2 (h : Int) : f h ≤ (t:Int)+h := (min_le_right ..).trans (min_le_right ..)
  have conc (a b : Int) (major : ∀ h, f h ≤ a*h+b) :
      (z-y)*f x+(y-x)*f z ≤ (z-x)*(a*y+b) := by
    calc
      _ ≤ (z-y)*(a*x+b)+(y-x)*(a*z+b) := add_le_add
        (mul_le_mul_of_nonneg_left (major x) (by omega))
        (mul_le_mul_of_nonneg_left (major z) (by omega))
      _ = _ := by ring
  have zero := conc 0 0 (by intro h; simpa using nonpos h)
  have neg := conc (-1) (t:Int) (by intro h; simpa [sub_eq_add_neg,add_comm] using up1 h)
  have pos := conc 1 (t:Int) (by intro h; simpa [add_comm] using up2 h)
  change (z-y)*f x+(y-x)*f z ≤ (z-x)*f y
  change _ ≤ (z-x)*min 0 (min ((t:Int)-y) ((t:Int)+y))
  by_cases inner : (t:Int)-y ≤ (t:Int)+y
  · rw [min_eq_left inner]
    by_cases outer : 0 ≤ (t:Int)-y
    · rw [min_eq_left outer]
      simpa using zero
    · rw [min_eq_right (by omega : (t:Int)-y ≤ 0)]
      simpa [sub_eq_add_neg,add_comm] using neg
  · rw [min_eq_right (by omega : (t:Int)+y ≤ (t:Int)-y)]
    by_cases outer : 0 ≤ (t:Int)+y
    · rw [min_eq_left outer]
      simpa using zero
    · rw [min_eq_right (by omega : (t:Int)+y ≤ 0)]
      simpa [add_comm] using pos

theorem signed_profile_concave (rs : Ramps) {x y z : Int} (xy : x ≤ y) (yz : y ≤ z) :
    (z-y)*signedProfile rs x+(y-x)*signedProfile rs z ≤ (z-x)*signedProfile rs y := by
  induction rs with
  | nil => simp [signedProfile,profile]
  | cons r rs ih =>
    have h := mul_le_mul_of_nonneg_left (signed_ramp_concave r.1 xy yz)
      (show 0 ≤ (r.2:Int) by omega)
    simp only [signedProfile,profile,List.map_cons,List.sum_cons] at ih ⊢
    linarith only [h,ih]

theorem midpoint_linear (rs : Ramps) (p r z : Int) (lo : -r ≤ z) (hi : z ≤ r)
    (mid : signedProfile rs (p-r)+signedProfile rs (p+r)=2*signedProfile rs p) :
    r*signedProfile rs (p+z)=r*signedProfile rs p+
      z*(signedProfile rs (p+r)-signedProfile rs p) := by
  have left : signedProfile rs (p-r)=2*signedProfile rs p-signedProfile rs (p+r) := by omega
  have full := signed_profile_concave rs (show p-r ≤ p+z by omega) (show p+z ≤ p+r by omega)
  rw [left] at full
  have lower : r*signedProfile rs p+z*(signedProfile rs (p+r)-signedProfile rs p) ≤
      r*signedProfile rs (p+z) := by nlinarith only [full]
  have upper : r*signedProfile rs (p+z) ≤
      r*signedProfile rs p+z*(signedProfile rs (p+r)-signedProfile rs p) := by
    by_cases positive : 0 ≤ z
    · have up := signed_profile_concave rs (show p-r ≤ p by omega) (show p ≤ p+z by omega)
      rw [left] at up
      nlinarith only [up]
    · have up := signed_profile_concave rs (show p+z ≤ p by omega) (show p ≤ p+r by omega)
      nlinarith only [up]
  exact le_antisymm upper lower

theorem midpoint_double (rs : Ramps) (p r z : Int) (lo : -r ≤ z) (hi : z ≤ r)
    (mid : signedProfile rs (p-r)+signedProfile rs (p+r)=2*signedProfile rs p) :
    2*r*signedProfile rs (p+z)=2*r*signedProfile rs p+
      z*(signedProfile rs (p+r)-signedProfile rs (p-r)) := by
  have line := midpoint_linear rs p r z lo hi mid
  have e : signedProfile rs (p-r)=2*signedProfile rs p-signedProfile rs (p+r) := by omega
  rw [e]
  linarith only [line]

theorem field_values_neg (ws : List Int) {z : Int} (h : z ∈ fieldValues ws) : -z ∈ fieldValues ws := by
  induction ws generalizing z with
  | nil => simpa [fieldValues] using h
  | cons w ws ih =>
    obtain ⟨x,hx,eq⟩ := (extend_values_mem w (fieldValues ws) z).mp h
    refine (extend_values_mem w (fieldValues ws) (-z)).mpr ⟨-x,ih hx,?_⟩
    rcases eq with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (by ring))
    · exact Or.inr (Or.inl (by ring))

#print axioms signed_profile_concave
#print axioms midpoint_double
#print axioms field_values_neg

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

