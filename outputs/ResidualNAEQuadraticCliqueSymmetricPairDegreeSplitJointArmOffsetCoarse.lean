import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSecant

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def offsetCoeff (scale offset : Nat) (w : Int) : Int :=
  (w+(offset:Int))/(scale:Int)

def offsetBreak (scale : Nat) (w : Int) : Nat :=
  scale-(w%(scale:Int)).natAbs

def offsetBreakRows (scale : Nat) (bs : Charges) : Ramps :=
  bs.map fun d => (offsetBreak scale d.2,1)

def offsetCandidates (scale : Nat) (bs : Charges) : List Nat :=
  (0::(bs.map fun d => offsetBreak scale d.2)).dedup.filter fun k => decide (k<scale)

theorem offset_remainder_bound (scale offset : Nat) (positive : 0<scale) (inside : offset<scale) (w : Int) :
    (w-(scale:Int)*offsetCoeff scale offset w).natAbs ≤ scale := by
  have pos : 0<(scale:Int) := by omega
  have h := Int.emod_add_mul_ediv (w+(offset:Int)) (scale:Int)
  have low := Int.emod_nonneg (w+(offset:Int)) (ne_of_gt pos)
  have high := Int.emod_lt_of_pos (w+(offset:Int)) pos
  unfold offsetCoeff
  rw [show w-(scale:Int)*((w+(offset:Int))/(scale:Int))=(w+(offset:Int))%(scale:Int)-(offset:Int) by linarith only [h]]
  omega

theorem offset_coeff_formula (scale offset : Nat) (positive : 0<scale) (inside : offset<scale) (w : Int) :
    offsetCoeff scale offset w=w/(scale:Int)+(if offsetBreak scale w≤offset then 1 else 0) := by
  have pos : 0<(scale:Int) := by omega
  have bal := Int.emod_add_mul_ediv w (scale:Int)
  have low := Int.emod_nonneg w (ne_of_gt pos)
  have high := Int.emod_lt_of_pos w pos
  have abs : ((w%(scale:Int)).natAbs:Int)=w%(scale:Int) := Int.ofNat_natAbs_of_nonneg low
  have cut : ((offsetBreak scale w:Nat):Int)=(scale:Int)-w%(scale:Int) := by
    unfold offsetBreak
    rw [Nat.cast_sub (by omega),abs]
  unfold offsetCoeff
  by_cases h : offsetBreak scale w≤offset
  · rw [ite_eq_left h]
    apply (Int.ediv_eq_iff_of_pos pos).mpr
    have le : (w%(scale:Int))+(offset:Int)≥(scale:Int) := by omega
    constructor <;> nlinarith only [bal,le,high,show (offset:Int)<(scale:Int) by omega]
  · rw [ite_eq_right h,add_zero]
    apply (Int.ediv_eq_iff_of_pos pos).mpr
    have le : (w%(scale:Int))+(offset:Int)<(scale:Int) := by omega
    constructor <;> nlinarith only [bal,le,low,show (0:Int)≤(offset:Int) by omega]

theorem offset_candidates_complete (scale : Nat) (bs : Charges) (k : Nat) (inside : k<scale) :
    ∃ j∈offsetCandidates scale bs, ∀ d∈bs,offsetCoeff scale k d.2=offsetCoeff scale j d.2 := by
  let rs := offsetBreakRows scale bs
  let j := activeThreshold rs k
  have spec := active_threshold_spec rs k
  have jmem : j∈0::bs.map (fun d => offsetBreak scale d.2) := by
    change activeThreshold rs k∈0::bs.map (fun d => offsetBreak scale d.2)
    simpa only [rs,offsetBreakRows,List.map_map,Function.comp_def] using spec.1
  have jle : j≤k := spec.2.1
  have inSet : j∈offsetCandidates scale bs := by
    unfold offsetCandidates
    exact List.mem_filter.mpr ⟨List.mem_dedup.mpr jmem,decide_eq_true_eq.mpr (by omega)⟩
  refine ⟨j,inSet,?_⟩
  intro d hd
  have mem : (offsetBreak scale d.2,1)∈rs := List.mem_map_of_mem hd
  have eq := spec.2.2 (offsetBreak scale d.2,1) mem
  rw [offset_coeff_formula scale k (by omega) inside,
    offset_coeff_formula scale j (by omega) (by omega)]
  change offsetBreak scale d.2≤k ↔ offsetBreak scale d.2≤j at eq
  simp [eq]

def quotientFineRows (scale : Nat) (f : Int→Int) (bs : Charges) : Charges :=
  transformedRows (fun w => w-(scale:Int)*f w) bs

theorem quotient_split_field (scale : Nat) (f : Int→Int) (bs : Charges) (s : Nat→Int) :
    fieldRows bs s=(scale:Int)*fieldRows (transformedRows f bs) s+
      fieldRows (quotientFineRows scale f bs) s := by
  induction bs with
  | nil => simp [quotientFineRows,transformedRows,fieldRows]
  | cons d bs ih =>
    change d.2*s d.1+fieldRows bs s=
      (scale:Int)*(f d.2*s d.1+fieldRows (transformedRows f bs) s)+
      ((d.2-(scale:Int)*f d.2)*s d.1+fieldRows (quotientFineRows scale f bs) s)
    rw [ih]
    ring

theorem quotient_fine_radius (scale : Nat) (f : Int→Int) (bs : Charges)
    (bound : ∀ d∈bs, (d.2-(scale:Int)*f d.2).natAbs ≤ scale) :
    baseRadius (quotientFineRows scale f bs) ≤ scale*bs.length := by
  induction bs with
  | nil => simp [quotientFineRows,transformedRows,baseRadius]
  | cons d bs ih =>
    have head := bound d List.mem_cons_self
    have tail := ih (fun e he => bound e (List.mem_cons_of_mem _ he))
    change (d.2-(scale:Int)*f d.2).natAbs+baseRadius (quotientFineRows scale f bs) ≤ scale*(bs.length+1)
    rw [Nat.mul_add,mul_one]
    omega

theorem quotient_sign_close {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (scale : Nat) (positive : 0<scale) (large : r.1 ≤ scale)
    (f : Int→Int) (bound : ∀ d∈bs, (d.2-(scale:Int)*f d.2).natAbs ≤ scale) (fit : SampleFits rs bs)
    {s u : Nat→Int} (hs : SignSpins s) (hu : SignSpins u)
    (same : signedRegion rs (fieldRows bs s)=signedRegion rs (fieldRows bs u)) :
    (fieldRows (transformedRows f bs) s-fieldRows (transformedRows f bs) u).natAbs≤2*bs.length+2 := by
  let qs := transformedRows f bs
  let fs := quotientFineRows scale f bs
  have a := quotient_split_field scale f bs s
  have b := quotient_split_field scale f bs u
  have h := sign_fields_close hr mass fit hs hu same
  have fsr := quotient_fine_radius scale f bs bound
  have sf := (field_radius fs s (sign_ternary hs)).trans fsr
  have uf := (field_radius fs u (sign_ternary hu)).trans fsr
  have pair := Int.natAbs_add_le (fieldRows bs s-fieldRows bs u) (-(fieldRows fs s-fieldRows fs u))
  have fine := Int.natAbs_add_le (fieldRows fs s) (-fieldRows fs u)
  have eq : (fieldRows bs s-fieldRows bs u)+ -(fieldRows fs s-fieldRows fs u)=
      (scale:Int)*(fieldRows qs s-fieldRows qs u) := by linarith only [a,b]
  rw [eq,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_neg] at pair
  rw [Int.natAbs_neg,← sub_eq_add_neg] at fine
  have bound : scale*(fieldRows qs s-fieldRows qs u).natAbs ≤ scale*(2*bs.length+2) :=
    by nlinarith only [h,sf,uf,pair,fine,large]
  exact Nat.le_of_mul_le_mul_left bound positive

theorem transformed_rows_names (f : Int→Int) (bs : Charges) :
    (transformedRows f bs).map Prod.fst=bs.map Prod.fst := by
  simp [transformedRows,List.map_map,Function.comp_def]

theorem quotient_sign_width {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (scale : Nat) (positive : 0<scale) (large : r.1 ≤ scale)
    (f : Int→Int) (bound : ∀ d∈bs, (d.2-(scale:Int)*f d.2).natAbs ≤ scale) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    (signValues ((transformedRows f bs).map Prod.snd)).length≤
      2*(rs.length+1)*(2*bs.length+3) := by
  classical
  let qs := transformedRows f bs
  let K := 2*bs.length+3
  let carrier := (signValues (qs.map Prod.snd)).toFinset
  let regions := (Finset.univ : Finset Bool).product (Finset.range (rs.length+1))
  let keys := regions.product (Finset.range K)
  have uq : (qs.map Prod.fst).Nodup := by unfold qs; rwa [transformed_rows_names]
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
    have near := quotient_sign_close hr mass scale positive large f bound fit sx.1 sy.1 (congrArg Prod.fst same)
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

theorem quotient_coarse_width {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (scale : Nat) (positive : 0<scale) (large : r.1 ≤ scale)
    (f : Int→Int) (bound : ∀ d∈bs, (d.2-(scale:Int)*f d.2).natAbs ≤ scale) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    (fieldValues ((transformedRows f bs).map Prod.snd)).length≤coarseHeadCap rs bs := by
  have uq : ((transformedRows f bs).map Prod.fst).Nodup := by rwa [transformed_rows_names]
  exact (ternary_width_from_signs _ uq).trans
    (Nat.pow_le_pow_left (quotient_sign_width hr mass scale positive large f bound fit unique) 2)

theorem offset_coarse_width {rs : Ramps} {bs : Charges} {r : Ramp}
    (hr : r∈rs) (mass : 0<r.2) (scale offset : Nat) (positive : 0<scale) (large : r.1 ≤ scale)
    (inside : offset<scale) (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup) :
    (fieldValues ((transformedRows (offsetCoeff scale offset) bs).map Prod.snd)).length≤coarseHeadCap rs bs :=
  quotient_coarse_width hr mass scale positive large (offsetCoeff scale offset)
    (fun d _ => offset_remainder_bound scale offset positive inside d.2) fit unique

#print axioms offset_coeff_formula
#print axioms offset_candidates_complete
#print axioms quotient_coarse_width
#print axioms offset_coarse_width

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

