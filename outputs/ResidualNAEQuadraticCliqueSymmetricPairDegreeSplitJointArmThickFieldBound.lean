import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSubsetTagDefectTail

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem profile_le_single_ramp (rs : Ramps) (r : Ramp) (hr : r ∈ rs) (k : Nat) :
    profile rs k≤(r.2:Int)*rampValue r.1 k := by
  induction rs with
  | nil => simp at hr
  | cons p rs ih =>
    change (p.2:Int)*rampValue p.1 k+profile rs k≤_
    rcases List.mem_cons.mp hr with rfl | mem
    · have tail := profile_nonpositive rs k
      linarith only [tail]
    · have tail := ih mem
      have head := mul_nonpos_of_nonneg_of_nonpos (show 0≤(p.2:Int) by omega)
        (min_le_left (0:Int) ((p.1:Int)-(k:Int)))
      change (p.2:Int)*rampValue p.1 k≤0 at head
      linarith only [tail,head]

theorem profile_zero_abs_bound {rs : Ramps} {r : Ramp} (hr : r ∈ rs) (positive : 0<r.2)
    {h : Int} (zero : signedProfile rs h=0) : h.natAbs≤r.1 := by
  by_contra away
  have le := profile_le_single_ramp rs r hr h.natAbs
  change profile rs h.natAbs=0 at zero
  rw [zero,rampValue,min_eq_right (by omega)] at le
  have neg : (r.1:Int)-(h.natAbs:Int)<0 := by omega
  have prod := mul_neg_of_pos_of_neg (show 0<(r.2:Int) by omega) neg
  omega

theorem sign_fields_close {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) {s t : Nat→Int} (hs : SignSpins s) (ht : SignSpins t)
    (same : signedRegion rs (fieldRows bs s)=signedRegion rs (fieldRows bs t)) :
    (fieldRows bs s-fieldRows bs t).natAbs≤2*r.1 := by
  obtain ⟨a,b⟩ := sign_decompose hs ht
  obtain ⟨mv,dv⟩ := midpoint_ternary (t:=t) hs
  have sEq : fieldRows bs s=fieldRows bs (midSpin s t)+fieldRows bs (diffSpin s t) := by
    conv_lhs => rw [a]
    exact field_add_spin ..
  have tEq : fieldRows bs t=fieldRows bs (midSpin s t)-fieldRows bs (diffSpin s t) := by
    conv_lhs => rw [b]
    exact field_sub_spin ..
  have mid : fieldRows bs s+fieldRows bs t=2*fieldRows bs (midSpin s t) := by omega
  have affine := signed_region_midpoint mid same
  have para := energy_parallelogram (sampledPatch rs bs) (midSpin s t) (diffSpin s t)
  rw [← a,← b,fit s (sign_ternary hs),fit t (sign_ternary ht),fit _ mv,fit _ dv] at para
  have zero : signedProfile rs (fieldRows bs (diffSpin s t))=0 := by omega
  have small := profile_zero_abs_bound hr positive zero
  rw [show fieldRows bs s-fieldRows bs t=2*fieldRows bs (diffSpin s t) by omega,Int.natAbs_mul]
  exact Nat.mul_le_mul_left 2 small

theorem sign_value_close {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup) {x y : Int}
    (hx : x∈signValues (bs.map Prod.snd)) (hy : y∈signValues (bs.map Prod.snd))
    (same : signedRegion rs x=signedRegion rs y) : (x-y).natAbs≤2*r.1 := by
  obtain ⟨s,hs,readS⟩ := sign_values_realized bs unique hx
  obtain ⟨t,ht,readT⟩ := sign_values_realized bs unique hy
  rw [← readS,← readT] at same ⊢
  exact sign_fields_close hr positive fit hs ht same

theorem field_value_sign_pair (bs : Charges) (unique : (bs.map Prod.fst).Nodup) {z : Int}
    (hz : z∈fieldValues (bs.map Prod.snd)) :
    ∃ p : Int×Int, p.1∈signValues (bs.map Prod.snd) ∧ p.2∈signValues (bs.map Prod.snd) ∧ p.1+p.2=2*z := by
  obtain ⟨s,valid,read⟩ := values_realized bs unique hz
  let a : Nat→Int := fun i => if s i=0 then 1 else s i
  let b : Nat→Int := fun i => if s i=0 then -1 else s i
  have va : SignSpins a := by
    intro i
    rcases valid i with h | h | h <;> simp [a,h]
  have vb : SignSpins b := by
    intro i
    rcases valid i with h | h | h <;> simp [b,h]
  have eq : (fun i => a i+b i)=(fun i => 2*s i) := by
    funext i
    rcases valid i with h | h | h <;> simp [a,b,h]
  have twice : fieldRows bs (fun i => 2*s i)=2*fieldRows bs s := by
    simpa only [← two_mul] using field_add_spin bs s s
  have total := field_add_spin bs a b
  rw [eq,twice,read] at total
  exact ⟨(fieldRows bs a,fieldRows bs b),actual_sign_values bs a va,actual_sign_values bs b vb,total.symm⟩

theorem separated_field_width {rs : Ramps} {bs : Charges} {r : Ramp} (hr : r∈rs) (positive : 0<r.2)
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (xs : List Int) (nodup : xs.Nodup) (reachable : ∀ x∈xs,x∈fieldValues (bs.map Prod.snd))
    (apart : ∀ x∈xs,∀ y∈xs,x≠y → 2*r.1<(x-y).natAbs) :
    xs.length≤(2*(rs.length+1))^2 := by
  classical
  let carrier := xs.toFinset
  let regions := (Finset.univ : Finset Bool).product (Finset.range (rs.length+1))
  let pairs := regions.product regions
  let rep (x : Int) : Int×Int := if h : x ∈ xs then Classical.choose (field_value_sign_pair bs unique (reachable x h)) else (0,0)
  have spec (x : Int) (hx : x∈xs) :
      (rep x).1∈signValues (bs.map Prod.snd) ∧ (rep x).2∈signValues (bs.map Prod.snd) ∧
        (rep x).1+(rep x).2=2*x := by
    unfold rep
    rw [dite_eq_left hx]
    exact Classical.choose_spec (field_value_sign_pair bs unique (reachable x hx))
  let key := fun x => (signedRegion rs (rep x).1,signedRegion rs (rep x).2)
  have one (x : Int) : signedRegion rs x∈regions :=
    Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by
      change segmentIndex rs x.natAbs<rs.length+1
      have h := segment_index_bound rs x.natAbs
      omega)⟩
  have into : ∀ x∈carrier,key x∈pairs := fun x _ => Finset.mem_product.mpr ⟨one _,one _⟩
  have inj : Set.InjOn key (carrier : Set Int) := by
    intro x hx y hy equal
    have mx : x∈xs := List.mem_toFinset.mp hx
    have my : y∈xs := List.mem_toFinset.mp hy
    have sx := spec x mx
    have sy := spec y my
    have l := sign_value_close hr positive fit unique sx.1 sy.1 (congrArg Prod.fst equal)
    have rr := sign_value_close hr positive fit unique sx.2.1 sy.2.1 (congrArg Prod.snd equal)
    have ident : 2*(x-y)=((rep x).1-(rep y).1)+((rep x).2-(rep y).2) := by omega
    have tri := Int.natAbs_add_le ((rep x).1-(rep y).1) ((rep x).2-(rep y).2)
    rw [← ident,Int.natAbs_mul] at tri
    have bound : (x-y).natAbs≤2*r.1 := by omega
    by_contra ne
    exact (Nat.not_lt_of_ge bound) (apart x mx y my ne)
  have count := Finset.card_le_card_of_injOn key into inj
  simpa [carrier,regions,pairs,List.toFinset_card_of_nodup nodup,pow_two] using count

#print axioms sign_fields_close
#print axioms field_value_sign_pair
#print axioms separated_field_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

