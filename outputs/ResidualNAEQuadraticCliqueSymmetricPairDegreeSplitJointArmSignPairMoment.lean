import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountDP
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def signPairSelectedSpins (rs : Ramps) (bs : Charges) (cs : SpinConditions) (k : SignPairState) :
    List (Nat → Int) :=
  ((labeledSignPairs bs).filter fun p=>signPairHullKey rs bs cs p==some k).map fun p=>midSpin p.1 p.2

theorem sign_pair_selected_count (rs : Ramps) (bs : Charges) (cs : SpinConditions) (k : SignPairState) :
    (signPairSpinKeys rs bs cs).count (some k)=(signPairSelectedSpins rs bs cs k).length := by
  unfold signPairSpinKeys signPairSelectedSpins
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter,List.length_map]
  rfl

theorem sign_pair_selected_mem {rs : Ramps} {bs : Charges} {cs : SpinConditions} {k : SignPairState} {s : Nat → Int} :
    s∈signPairSelectedSpins rs bs cs k↔
      ∃ p∈labeledSignPairs bs,signPairHullKey rs bs cs p=some k ∧ midSpin p.1 p.2=s := by
  simp [signPairSelectedSpins,List.mem_map,List.mem_filter,beq_iff_eq,and_assoc]

theorem sign_pair_selected_valid {rs : Ramps} {bs : Charges} {cs : SpinConditions} {k : SignPairState} {s : Nat → Int}
    (mem : s∈signPairSelectedSpins rs bs cs k) : Ternary s := by
  obtain ⟨p,pm,_,rfl⟩ := sign_pair_selected_mem.mp mem
  exact (midpoint_ternary (t:=p.2) (labeled_sign_pairs_valid pm).1).1

theorem sign_pair_selected_condition_filter {rs : Ramps} {bs : Charges} {cs : SpinConditions} {k : SignPairState}
    (support : conditionsSupported bs cs) :
    signPairSelectedSpins rs bs cs k=
      (signPairSelectedSpins rs bs [] k).filter (fun s=>conditionsHold cs s) := by
  unfold signPairSelectedSpins
  rw [List.filter_map]
  congr 1
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  have empty : localSpinConditions bs [] (midSpin p.1 p.2)=true := by
    apply List.all_eq_true.mpr
    intro d _
    rfl
  unfold signPairHullKey
  rw [local_conditions_exact support,empty]
  by_cases h : conditionsHold cs (midSpin p.1 p.2)=true
  · simp [h]
  · have no : conditionsHold cs (midSpin p.1 p.2)=false := Bool.eq_false_iff.mpr h
    simp [no]

def signPairComputedCount (rs : Ramps) (bs : Charges) (cs : SpinConditions) (k : SignPairState) : Nat :=
  ((signPairCountRun rs cs bs).map fun tab=>signPairCountLookup tab k).getD 0

theorem sign_pair_computed_count_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs)
    (cs : SpinConditions) (k : SignPairState) :
    signPairComputedCount rs bs cs k=(signPairSelectedSpins rs bs cs k).length := by
  unfold signPairComputedCount
  rw [sign_pair_count_run_exact unique hit cs k,sign_pair_selected_count]

def signPairConditionalSum (rs : Ramps) (bs : Charges) (k : SignPairState) (ts : ConditionalPolynomial) : Int :=
  (ts.map fun t=>t.1*(signPairComputedCount rs bs t.2 k:Int)).sum

theorem sign_pair_conditional_sum_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    {k : SignPairState} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs)
    (support : polynomialSupported bs ts) :
    signPairConditionalSum rs bs k ts=
      ((signPairSelectedSpins rs bs [] k).map (fun s=>conditionalPolynomialValue s ts)).sum := by
  induction ts with
  | nil => simp [signPairConditionalSum,conditionalPolynomialValue]
  | cons t ts ih =>
    have one : t.1*(signPairComputedCount rs bs t.2 k:Int)=
        ((signPairSelectedSpins rs bs [] k).map (fun s=>conditionalTermValue s t)).sum := by
      rw [conditional_term_sum,sign_pair_computed_count_exact unique hit,
        sign_pair_selected_condition_filter (support t List.mem_cons_self)]
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    change t.1*(signPairComputedCount rs bs t.2 k:Int)+signPairConditionalSum rs bs k ts=_
    rw [one,tail]
    have split : (fun s=>conditionalPolynomialValue s (t::ts))=
        fun s=>conditionalTermValue s t+conditionalPolynomialValue s ts := by
      funext s
      rfl
    rw [split,List.sum_map_add]

def signPairConditionalZero (rs : Ramps) (bs : Charges) (k : SignPairState) (ts : ConditionalPolynomial) : Bool :=
  signPairConditionalSum rs bs k (conditionalProduct ts ts)==0

theorem sign_pair_conditional_zero_exact {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    {k : SignPairState} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs)
    (support : polynomialSupported bs ts) :
    signPairConditionalZero rs bs k ts=true↔
      ∀ s∈signPairSelectedSpins rs bs [] k,conditionalPolynomialValue s ts=0 := by
  unfold signPairConditionalZero
  rw [beq_iff_eq,sign_pair_conditional_sum_exact unique hit (conditional_product_supported support support)]
  have eq : (signPairSelectedSpins rs bs [] k).map (fun s=>conditionalPolynomialValue s (conditionalProduct ts ts))=
      (signPairSelectedSpins rs bs [] k).map (fun s=>(conditionalPolynomialValue s ts)^2) := by
    apply List.map_congr_left
    intro s _
    rw [conditional_product_value,pow_two]
  rw [eq,spin_square_sum_zero]

def signPairRange (k : SignPairState) : ScoreRange :=
  (signFieldMid k.1.1.1 k.2.1.1,signFieldMid k.1.1.2 k.2.1.2)

theorem sign_field_mid_mono {a b c d : Int} (ac : a ≤ c) (bd : b ≤ d) :
    signFieldMid a b ≤ signFieldMid c d := by unfold signFieldMid; omega

theorem sign_pair_selected_range {rs : Ramps} {bs : Charges} {hs : List SignHullSummary} {k : SignPairState}
    (hit : signHullRun rs (bs.map Prod.snd)=some hs) {s : Nat → Int}
    (mem : s∈signPairSelectedSpins rs bs [] k) :
    (signPairRange k).1 ≤ fieldRows bs s ∧ fieldRows bs s ≤ (signPairRange k).2 := by
  obtain ⟨p,pm,key,rfl⟩ := sign_pair_selected_mem.mp mem
  have valid := labeled_sign_pairs_valid pm
  obtain ⟨_,al,ah,bl,bh⟩ := sign_pair_key_exact hit [] p valid key
  rw [field_midpoint_pair bs p valid]
  exact ⟨sign_field_mid_mono al bl,sign_field_mid_mono ah bh⟩

theorem positive_fine_target_identity {rs : Ramps} {lo hi z : Int}
    (pass : PositiveHullUnbroken rs lo hi) (low : lo ≤ z) (high : z ≤ hi) :
    let l := fineFiberTarget rs 0 (lo,hi)
    l.1≠0 ∧ l.1*signedProfile rs z=l.2.1*z+l.2.2 := by
  by_cases same : lo=hi
  · have h : z=lo := by omega
    simp [fineFiberTarget,same,h]
  · have line := positive_hull_interpolation low high pass
    simp only [fineFiberTarget,same,ite_false,zero_add]
    refine ⟨by omega,?_⟩
    linear_combination line

def signPairErrorTerms (rs : Ramps) (bs : Charges) (k : SignPairState) : ConditionalPolynomial :=
  let l := fineFiberTarget rs 0 (signPairRange k)
  conditionalScale l.1 (energyConditionTerms (sampledPatch rs bs))++
    linearConditionTerms (-l.2.1) bs++[(-l.2.2,[])]

theorem sign_pair_error_terms_value (rs : Ramps) (bs : Charges) (k : SignPairState)
    (s : Nat → Int) (valid : Ternary s) :
    let l := fineFiberTarget rs 0 (signPairRange k)
    conditionalPolynomialValue s (signPairErrorTerms rs bs k)=
      l.1*energy (sampledPatch rs bs) s-l.2.1*fieldRows bs s-l.2.2 := by
  unfold signPairErrorTerms
  rw [conditional_value_append,conditional_value_append,conditional_scale_value,
    energy_condition_value _ valid,linear_condition_value _ _ _ valid]
  simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold]
  ring

theorem sign_pair_error_terms_supported (rs : Ramps) (bs : Charges) (k : SignPairState) :
    polynomialSupported bs (signPairErrorTerms rs bs k) := by
  unfold signPairErrorTerms
  apply polynomial_supported_append
  · apply polynomial_supported_append
    · exact conditional_scale_supported _ (sampled_condition_supported rs (fun _ h=>List.mem_map_of_mem h))
    · exact linear_condition_supported _ (fun _ h=>List.mem_map_of_mem h)
  · intro t mem c bad
    have eq : t=(-((fineFiberTarget rs 0 (signPairRange k)).2.2),[]) := List.mem_singleton.mp mem
    rw [eq] at bad
    contradiction

def signPairComponentCheck (rs : Ramps) (bs : Charges) (k : SignPairState) : Bool :=
  positiveHullCheck rs (signPairRange k).1 (signPairRange k).2 &&
    signPairConditionalZero rs bs k (signPairErrorTerms rs bs k)

theorem sign_pair_component_moment {rs : Ramps} {bs : Charges} {hs : List SignHullSummary}
    {k : SignPairState} (unique : (bs.map Prod.fst).Nodup) (hit : signHullRun rs (bs.map Prod.snd)=some hs)
    (pass : PositiveHullUnbroken rs (signPairRange k).1 (signPairRange k).2) :
    signPairConditionalZero rs bs k (signPairErrorTerms rs bs k)=true↔
      ∀ s∈signPairSelectedSpins rs bs [] k,energy (sampledPatch rs bs) s=signedProfile rs (fieldRows bs s) := by
  rw [sign_pair_conditional_zero_exact unique hit (sign_pair_error_terms_supported rs bs k)]
  have exact (s : Nat → Int) (mem : s∈signPairSelectedSpins rs bs [] k) :
      conditionalPolynomialValue s (signPairErrorTerms rs bs k)=0↔
        energy (sampledPatch rs bs) s=signedProfile rs (fieldRows bs s) := by
    have valid := sign_pair_selected_valid mem
    obtain ⟨lo,hi⟩ := sign_pair_selected_range hit mem
    have identity := positive_fine_target_identity pass lo hi
    have error := sign_pair_error_terms_value rs bs k s valid
    let l := fineFiberTarget rs 0 (signPairRange k)
    change l.1≠0 ∧ l.1*signedProfile rs (fieldRows bs s)=l.2.1*fieldRows bs s+l.2.2 at identity
    change conditionalPolynomialValue s (signPairErrorTerms rs bs k)=
      l.1*energy (sampledPatch rs bs) s-l.2.1*fieldRows bs s-l.2.2 at error
    constructor
    · intro zero
      apply mul_left_cancel₀ identity.1
      linarith only [error,identity.2,zero]
    · intro fit
      rw [fit] at error
      linarith only [error,identity.2]
  exact ⟨fun all s m=>(exact s m).mp (all s m),fun all s m=>(exact s m).mpr (all s m)⟩

#print axioms sign_pair_conditional_sum_exact
#print axioms sign_pair_conditional_zero_exact
#print axioms sign_pair_selected_range
#print axioms sign_pair_component_moment

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

