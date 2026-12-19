import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalEnergyTerms

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

theorem selected_fiber_condition_filter {bs : Charges} {cs : SpinConditions} {q : Int}
    (support : conditionsSupported bs cs) :
    selectedFiberSpins bs cs q=
      (selectedFiberSpins bs [] q).filter (fun s=>conditionsHold cs s) := by
  unfold selectedFiberSpins
  rw [List.filter_filter]
  apply List.filter_congr
  intro s _
  have empty : localSpinConditions bs [] s=true := by
    apply List.all_eq_true.mpr
    intro d _
    rfl
  rw [local_conditions_exact support,empty]
  simp [Bool.and_comm]

theorem conditional_term_sum (ss : List (Nat→Int)) (t : ConditionalTerm) :
    (ss.map (fun s=>conditionalTermValue s t)).sum=
      t.1*((ss.filter (fun s=>conditionsHold t.2 s)).length:Int) := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases pass : conditionsHold t.2 s=true
    · simp [conditionalTermValue,pass,mul_add,add_comm]
    · have fail : conditionsHold t.2 s=false := Bool.eq_false_iff.mpr pass
      simp [conditionalTermValue,fail]

def conditionalFiberSum (keys : List Int) (bs : Charges) (q : Int) (ts : ConditionalPolynomial) : Int :=
  (ts.map fun t=>t.1*(computedFiberCount keys t.2 bs q:Int)).sum

theorem conditional_fiber_term_sum {keys : List Int} {bs : Charges} {q : Int} {t : ConditionalTerm}
    (unique : (bs.map Prod.fst).Nodup) (cover : ∀ k∈fieldValues (bs.map Prod.snd),k∈keys)
    (support : conditionsSupported bs t.2) :
    t.1*(computedFiberCount keys t.2 bs q:Int)=
      ((selectedFiberSpins bs [] q).map (fun s=>conditionalTermValue s t)).sum := by
  rw [conditional_term_sum,computed_fiber_count_exact unique cover]
  unfold exactFiberCount
  rw [selected_fiber_condition_filter support]

theorem conditional_fiber_sum_exact {keys : List Int} {bs : Charges} {q : Int} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (cover : ∀ k∈fieldValues (bs.map Prod.snd),k∈keys)
    (support : polynomialSupported bs ts) :
    conditionalFiberSum keys bs q ts=
      ((selectedFiberSpins bs [] q).map (fun s=>conditionalPolynomialValue s ts)).sum := by
  induction ts with
  | nil =>
    simp [conditionalFiberSum,conditionalPolynomialValue]
  | cons t ts ih =>
    have one := conditional_fiber_term_sum (q:=q) unique cover (support t List.mem_cons_self)
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    change t.1*(computedFiberCount keys t.2 bs q:Int)+conditionalFiberSum keys bs q ts=_
    rw [one,tail]
    have split : (fun s=>conditionalPolynomialValue s (t::ts))=
        fun s=>conditionalTermValue s t+conditionalPolynomialValue s ts := by
      funext s
      rfl
    rw [split,List.sum_map_add]

def conditionalFiberZero (keys : List Int) (bs : Charges) (q : Int) (ts : ConditionalPolynomial) : Bool :=
  conditionalFiberSum keys bs q (conditionalProduct ts ts)==0

theorem spin_square_sum_zero (ss : List (Nat→Int)) (f : (Nat→Int)→Int) :
    (ss.map (fun s=>f s^2)).sum=0↔∀ s∈ss,f s=0 := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    have nn : 0≤(ss.map fun p=>f p^2).sum := by
      apply List.sum_nonneg
      intro a ha
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      positivity
    simp only [List.map_cons,List.sum_cons,List.mem_cons,forall_eq_or_imp]
    constructor
    · intro eq
      have head : f s=0 := by nlinarith only [eq,nn,sq_nonneg (f s)]
      have tail : (ss.map fun p=>f p^2).sum=0 := by rw [head] at eq; simpa using eq
      exact ⟨head,ih.mp tail⟩
    · rintro ⟨head,tail⟩
      simp [head,ih.mpr tail]
theorem conditional_fiber_zero_exact {keys : List Int} {bs : Charges} {q : Int} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (cover : ∀ k∈fieldValues (bs.map Prod.snd),k∈keys)
    (support : polynomialSupported bs ts) :
    conditionalFiberZero keys bs q ts=true↔
      ∀ s∈selectedFiberSpins bs [] q,conditionalPolynomialValue s ts=0 := by
  unfold conditionalFiberZero
  rw [beq_iff_eq,conditional_fiber_sum_exact unique cover (conditional_product_supported support support)]
  have eq : (selectedFiberSpins bs [] q).map (fun s=>conditionalPolynomialValue s (conditionalProduct ts ts))=
      (selectedFiberSpins bs [] q).map (fun s=>(conditionalPolynomialValue s ts)^2) := by
    apply List.map_congr_left
    intro s _
    rw [conditional_product_value,pow_two]
  rw [eq,spin_square_sum_zero]

theorem conditional_fiber_count_controls :
    computedFiberCount [-2,-1,0,1,2] [] [(0,1),(1,1)] 0=3 ∧
    computedFiberCount [-2,-1,0,1,2] [(0,1)] [(0,1),(1,1)] 0=1 ∧
    computedFiberCount [-2,-1,0,1,2] [(0,1),(0,-1)] [(0,1),(1,1)] 0=0 := by decide

#print axioms conditional_fiber_sum_exact
#print axioms conditional_fiber_zero_exact
#print axioms conditional_fiber_count_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
