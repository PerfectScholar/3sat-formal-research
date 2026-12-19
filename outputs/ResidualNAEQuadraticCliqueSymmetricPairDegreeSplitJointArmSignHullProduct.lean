import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullCurvature

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem sign_mid_triple_unbroken {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {a b c y : Int}
    (ha : a∈signValues (bs.map Prod.snd)) (hb : b∈signValues (bs.map Prod.snd))
    (hc : c∈signValues (bs.map Prod.snd)) (hy : y∈signValues (bs.map Prod.snd))
    (ab : a<b) (bc : b<c) (unbroken : PositiveHullUnbroken rs a c) :
    PositiveHullUnbroken rs (signFieldMid a y) (signFieldMid c y) := by
  obtain ⟨ma,da,ia⟩ := sign_field_pair_identity unique fit ha hy
  obtain ⟨mb,db,ib⟩ := sign_field_pair_identity unique fit hb hy
  obtain ⟨mc,dc,ic⟩ := sign_field_pair_identity unique fit hc hy
  have mlo : signFieldMid a y<signFieldMid b y := by omega
  have mhi : signFieldMid b y<signFieldMid c y := by omega
  have dlo : signFieldDiff a y<signFieldDiff b y := by omega
  have dhi : signFieldDiff b y<signFieldDiff c y := by omega
  have ml := signed_profile_concave rs mlo.le mhi.le
  have dl := signed_profile_concave rs dlo.le dhi.le
  have mscale : (c-b)*signedProfile rs (signFieldMid a y)+(b-a)*signedProfile rs (signFieldMid c y)  ≤ 
      (c-a)*signedProfile rs (signFieldMid b y) := by
    rw [show c-b=2*(signFieldMid c y-signFieldMid b y) by omega,
      show b-a=2*(signFieldMid b y-signFieldMid a y) by omega,
      show c-a=2*(signFieldMid c y-signFieldMid a y) by omega]
    linarith only [ml]
  have dscale : (c-b)*signedProfile rs (signFieldDiff a y)+(b-a)*signedProfile rs (signFieldDiff c y)  ≤ 
      (c-a)*signedProfile rs (signFieldDiff b y) := by
    rw [show c-b=2*(signFieldDiff c y-signFieldDiff b y) by omega,
      show b-a=2*(signFieldDiff b y-signFieldDiff a y) by omega,
      show c-a=2*(signFieldDiff c y-signFieldDiff a y) by omega]
    linarith only [dl]
  have line := positive_hull_interpolation ab.le bc.le unbroken
  have total : 2*((c-a)*(signedProfile rs (signFieldMid b y)+signedProfile rs (signFieldDiff b y)))=
      2*((c-b)*(signedProfile rs (signFieldMid a y)+signedProfile rs (signFieldDiff a y))+
        (b-a)*(signedProfile rs (signFieldMid c y)+signedProfile rs (signFieldDiff c y))) := by
    linear_combination line-(c-a)*ib+(c-b)*ia+(b-a)*ic
  have eq : (c-a)*signedProfile rs (signFieldMid b y)=
      (c-b)*signedProfile rs (signFieldMid a y)+(b-a)*signedProfile rs (signFieldMid c y) := by
    linarith only [total,mscale,dscale]
  rw [show c-b=2*(signFieldMid c y-signFieldMid b y) by omega,
    show b-a=2*(signFieldMid b y-signFieldMid a y) by omega,
    show c-a=2*(signFieldMid c y-signFieldMid a y) by omega] at eq
  apply chord_equality_unbroken mlo mhi
  linarith only [eq]

theorem sign_field_mid_comm (x y : Int) : signFieldMid x y=signFieldMid y x := by
  unfold signFieldMid
  rw [add_comm]

-- When both input hulls have an internal reachable value, the wider one supplies
-- an affine midpoint interval for each of three positions of the other.
theorem sign_mid_product_wider {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {a b c u v w : Int}
    (ha : a∈signValues (bs.map Prod.snd)) (hb : b∈signValues (bs.map Prod.snd))
    (hc : c∈signValues (bs.map Prod.snd)) (hu : u∈signValues (bs.map Prod.snd))
    (hv : v∈signValues (bs.map Prod.snd)) (hw : w∈signValues (bs.map Prod.snd))
    (ab : a<b) (bc : b<c) (uv : u<v) (vw : v<w)
    (wide : w-u ≤ c-a) (unbroken : PositiveHullUnbroken rs a c) :
    PositiveHullUnbroken rs (signFieldMid a u) (signFieldMid c w) := by
  have left := sign_mid_triple_unbroken unique fit ha hb hc hu ab bc unbroken
  have middle := sign_mid_triple_unbroken unique fit ha hb hc hv ab bc unbroken
  have right := sign_mid_triple_unbroken unique fit ha hb hc hw ab bc unbroken
  have a0 := (sign_field_pair_identity unique fit ha hu).1
  have a1 := (sign_field_pair_identity unique fit hc hu).1
  have b0 := (sign_field_pair_identity unique fit ha hv).1
  have b1 := (sign_field_pair_identity unique fit hc hv).1
  have c0 := (sign_field_pair_identity unique fit ha hw).1
  have c1 := (sign_field_pair_identity unique fit hc hw).1
  intro r mem mass
  have cover (k : Int) (lo : signFieldMid a u<k) (hi : k<signFieldMid c w) :
      (signFieldMid a u<k ∧ k<signFieldMid c u) ∨
      (signFieldMid a v<k ∧ k<signFieldMid c v) ∨
      (signFieldMid a w<k ∧ k<signFieldMid c w) := by omega
  obtain ⟨lneg,lpos⟩ := left r mem mass
  obtain ⟨mneg,mpos⟩ := middle r mem mass
  obtain ⟨rneg,rpos⟩ := right r mem mass
  constructor <;> intro h
  · rcases cover (-(r.1:Int)) h.1 h.2 with h | h | h
    · exact lneg h
    · exact mneg h
    · exact rneg h
  · rcases cover (r.1:Int) h.1 h.2 with h | h | h
    · exact lpos h
    · exact mpos h
    · exact rpos h

def SignHullNonbinary (bs : Charges) (lo hi : Int) : Prop :=
  lo=hi ∨ ∃ mid∈signValues (bs.map Prod.snd),lo<mid ∧ mid<hi

theorem sign_mid_product_unbroken {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (fit : SampleFits rs bs)
    {a c u w : Int}
    (ha : a∈signValues (bs.map Prod.snd)) (hc : c∈signValues (bs.map Prod.snd))
    (hu : u∈signValues (bs.map Prod.snd)) (hw : w∈signValues (bs.map Prod.snd))
    (first : PositiveHullUnbroken rs a c) (second : PositiveHullUnbroken rs u w)
    (richA : SignHullNonbinary bs a c) (richB : SignHullNonbinary bs u w) :
    PositiveHullUnbroken rs (signFieldMid a u) (signFieldMid c w) := by
  rcases richA with eq | ⟨b,hb,ab,bc⟩
  · subst c
    rcases richB with eq | ⟨v,hv,uv,vw⟩
    · subst w
      intro r mem mass
      omega
    · rw [sign_field_mid_comm a u,sign_field_mid_comm a w]
      exact sign_mid_triple_unbroken unique fit hu hv hw ha uv vw second
  · rcases richB with eq | ⟨v,hv,uv,vw⟩
    · subst w
      exact sign_mid_triple_unbroken unique fit ha hb hc hu ab bc first
    · by_cases wide : w-u ≤ c-a
      · exact sign_mid_product_wider unique fit ha hb hc hu hv hw ab bc uv vw wide first
      · rw [sign_field_mid_comm a u,sign_field_mid_comm c w]
        exact sign_mid_product_wider unique fit hu hv hw ha hb hc uv vw ab bc (by omega) second

theorem ternary_spin_as_sign_mid (s : Nat → Int) (valid : Ternary s) :
    ∃ a b,SignSpins a ∧ SignSpins b ∧ midSpin a b=s := by
  let a : Nat → Int := fun i=>if s i=0 then 1 else s i
  let b : Nat → Int := fun i=>if s i=0 then -1 else s i
  have va : SignSpins a := by
    intro i
    rcases valid i with h | h | h <;> simp [a,h]
  have vb : SignSpins b := by
    intro i
    rcases valid i with h | h | h <;> simp [b,h]
  refine ⟨a,b,va,vb,?_⟩
  funext i
  rcases valid i with h | h | h <;> simp [midSpin,a,b,h]

#print axioms sign_mid_triple_unbroken
#print axioms sign_mid_product_wider
#print axioms sign_mid_product_unbroken
#print axioms ternary_spin_as_sign_mid

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

