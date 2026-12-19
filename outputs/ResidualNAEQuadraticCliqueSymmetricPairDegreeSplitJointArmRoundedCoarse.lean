import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFlatTailNarrowBarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def roundedCoarse (t : Nat) (bs : Charges) : Charges :=
  bs.map fun d => (d.1,d.2/(t:Int))

def roundedFine (t : Nat) (bs : Charges) : Charges :=
  bs.map fun d => (d.1,d.2%(t:Int))

theorem rounded_coarse_names (t : Nat) (bs : Charges) :
    (roundedCoarse t bs).map Prod.fst=bs.map Prod.fst := by
  simp [roundedCoarse,List.map_map,Function.comp_def]

theorem rounded_field_split (t : Nat) (bs : Charges) (s : Nat→Int) :
    fieldRows bs s=(t:Int)*fieldRows (roundedCoarse t bs) s+fieldRows (roundedFine t bs) s := by
  induction bs with
  | nil => simp [roundedCoarse,roundedFine,fieldRows]
  | cons d bs ih =>
    have div := Int.emod_add_mul_ediv d.2 (t:Int)
    change d.2*s d.1+fieldRows bs s=
      (t:Int)*((d.2/(t:Int))*s d.1+fieldRows (roundedCoarse t bs) s)+
      ((d.2%(t:Int))*s d.1+fieldRows (roundedFine t bs) s)
    linarith only [ih,show d.2*s d.1=((t:Int)*(d.2/(t:Int))+(d.2%(t:Int)))*s d.1 by rw [add_comm,div]]

theorem rounded_fine_radius (t : Nat) (positive : 0<t) (bs : Charges) :
    baseRadius (roundedFine t bs)≤t*bs.length := by
  induction bs with
  | nil => simp [roundedFine,baseRadius]
  | cons d bs ih =>
    have pos : 0<(t:Int) := by omega
    have lo := Int.emod_nonneg d.2 (ne_of_gt pos)
    have hi := Int.emod_lt_of_pos d.2 pos
    have abs : ((d.2%(t:Int)).natAbs:Int)=d.2%(t:Int) := Int.ofNat_natAbs_of_nonneg lo
    change (d.2%(t:Int)).natAbs+baseRadius (roundedFine t bs)≤t*(bs.length+1)
    rw [Nat.mul_add,mul_one]
    omega

theorem rounded_sign_close {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (positive : 0<r.1) (fit : SampleFits rs bs)
    {s u : Nat→Int} (hs : SignSpins s) (hu : SignSpins u)
    (same : signedRegion rs (fieldRows bs s)=signedRegion rs (fieldRows bs u)) :
    (fieldRows (roundedCoarse r.1 bs) s-fieldRows (roundedCoarse r.1 bs) u).natAbs≤2*bs.length+2 := by
  let t := r.1
  let qs := roundedCoarse t bs
  let fs := roundedFine t bs
  have a := rounded_field_split t bs s
  have b := rounded_field_split t bs u
  have h := sign_fields_close hr mass fit hs hu same
  have fsr := rounded_fine_radius t positive bs
  have sf := (field_radius fs s (sign_ternary hs)).trans fsr
  have uf := (field_radius fs u (sign_ternary hu)).trans fsr
  have pair := Int.natAbs_add_le (fieldRows bs s-fieldRows bs u) (-(fieldRows fs s-fieldRows fs u))
  have fine := Int.natAbs_add_le (fieldRows fs s) (-fieldRows fs u)
  have eq : (fieldRows bs s-fieldRows bs u)+ -(fieldRows fs s-fieldRows fs u)=
      (t:Int)*(fieldRows qs s-fieldRows qs u) := by linarith only [a,b]
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at pair
  rw [Int.natAbs_neg,← sub_eq_add_neg] at fine
  have bound : t*(fieldRows qs s-fieldRows qs u).natAbs≤t*(2*bs.length+2) := by nlinarith only [h,sf,uf,pair,fine]
  exact Nat.le_of_mul_le_mul_left bound positive

theorem int_mod_separation (k : Nat) (_positive : 0<k) {a b : Int}
    (same : a%(k:Int)=b%(k:Int)) (close : (a-b).natAbs<k) : a=b := by
  have apos := Int.emod_add_mul_ediv a (k:Int)
  have bpos := Int.emod_add_mul_ediv b (k:Int)
  have eq : a-b=(k:Int)*(a/(k:Int)-b/(k:Int)) := by linarith only [apos,bpos,same]
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast] at close
  have z : (a/(k:Int)-b/(k:Int)).natAbs=0 := by
    by_contra nz
    have one : 1≤(a/(k:Int)-b/(k:Int)).natAbs := by omega
    have le := Nat.mul_le_mul_left k one
    omega
  rw [Int.natAbs_eq_zero.mp z,mul_zero] at eq
  omega

theorem rounded_sign_width {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (positive : 0<r.1) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    (signValues ((roundedCoarse r.1 bs).map Prod.snd)).length≤
      2*(rs.length+1)*(2*bs.length+3) := by
  classical
  let qs := roundedCoarse r.1 bs
  let K := 2*bs.length+3
  let carrier := (signValues (qs.map Prod.snd)).toFinset
  let regions := (Finset.univ : Finset Bool).product (Finset.range (rs.length+1))
  let keys := regions.product (Finset.range K)
  have uq : (qs.map Prod.fst).Nodup := by unfold qs; rwa [rounded_coarse_names]
  let rep (q : Int) : Nat→Int := if h : q∈signValues (qs.map Prod.snd)
    then Classical.choose (sign_values_realized qs uq h) else fun _ => 1
  have spec (q : Int) (h : q∈signValues (qs.map Prod.snd)) :
      SignSpins (rep q) ∧ fieldRows qs (rep q)=q := by
    unfold rep
    rw [dite_eq_left h]
    exact Classical.choose_spec (sign_values_realized qs uq h)
  let key (q : Int) := (signedRegion rs (fieldRows bs (rep q)),(q%(K:Int)).natAbs)
  have posK : 0<(K:Int) := by unfold K; omega
  have into : ∀ q∈carrier,key q∈keys := by
    intro q _
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr ?_⟩,Finset.mem_range.mpr ?_⟩
    · change segmentIndex rs (fieldRows bs (rep q)).natAbs<rs.length+1
      have h := segment_index_bound rs (fieldRows bs (rep q)).natAbs
      omega
    · have lo := Int.emod_nonneg q (ne_of_gt posK)
      have hi := Int.emod_lt_of_pos q posK
      change (q%(K:Int)).natAbs<K
      omega
  have inj : Set.InjOn key (carrier : Set Int) := by
    intro x hx y hy same
    have sx := spec x (List.mem_toFinset.mp hx)
    have sy := spec y (List.mem_toFinset.mp hy)
    have near := rounded_sign_close hr mass positive fit sx.1 sy.1 (congrArg Prod.fst same)
    change (fieldRows qs (rep x)-fieldRows qs (rep y)).natAbs≤2*bs.length+2 at near
    rw [sx.2,sy.2] at near
    have modAbs := congrArg Prod.snd same
    change (x%(K:Int)).natAbs=(y%(K:Int)).natAbs at modAbs
    have xm := Int.emod_nonneg x (ne_of_gt posK)
    have ym := Int.emod_nonneg y (ne_of_gt posK)
    apply int_mod_separation K (by unfold K; omega) (by omega)
    unfold K
    omega
  have count := Finset.card_le_card_of_injOn key into inj
  simpa [carrier,keys,regions,qs,K,List.toFinset_card_of_nodup (sign_values_nodup _)] using count

theorem rounded_coarse_width {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (positive : 0<r.1) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    (fieldValues ((roundedCoarse r.1 bs).map Prod.snd)).length≤
      (2*(rs.length+1)*(2*bs.length+3))^2 := by
  have uq : ((roundedCoarse r.1 bs).map Prod.fst).Nodup := by rwa [rounded_coarse_names]
  exact (ternary_width_from_signs _ uq).trans
    (Nat.pow_le_pow_left (rounded_sign_width hr mass positive fit unique) 2)

#print axioms rounded_field_split
#print axioms rounded_fine_radius
#print axioms rounded_coarse_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

