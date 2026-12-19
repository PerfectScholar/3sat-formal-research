import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountBound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHybridFiberMoment

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev ThickMomentData := (Nat×ThickCountTable)×List ThickPreparedLayer

def thickMomentData (rs : Ramps) (radius : Nat) (keys : List Int) (rows : GridRows) : ThickMomentData :=
  ((3^rows.length,thickCountStart (unitFiberRunRadius keys radius []) radius),
    thickPrepareLayers rs radius keys rows)

def thickDataReady (data : ThickMomentData) : Bool :=
  data.2.all (fun stage=>stage.2.isSome)

def thickSelectedSpins (keys : List Int) (radius : Nat) (rows : GridRows) (cs : SpinConditions) (k : ThickComponentId) :
    List (Nat→Int) :=
  (labeledSpins (gridCoarse rows)).filter fun s=>thickSpinKey keys radius rows cs s==some k

theorem thick_selected_spins_count (keys : List Int) (radius : Nat) (rows : GridRows) (cs : SpinConditions) (k : ThickComponentId) :
    (thickSpinKeys keys radius rows cs).count (some k)=(thickSelectedSpins keys radius rows cs k).length := by
  unfold thickSpinKeys thickSelectedSpins
  rw [List.count_eq_countP,List.countP_map,List.countP_eq_length_filter]
  rfl

theorem thick_selected_condition_filter {keys : List Int} {radius : Nat} {rows : GridRows}
    {cs : SpinConditions} {k : ThickComponentId}
    (support : conditionsSupported (gridCoarse rows) cs) :
    thickSelectedSpins keys radius rows cs k=
      (thickSelectedSpins keys radius rows [] k).filter (fun s=>conditionsHold cs s) := by
  unfold thickSelectedSpins
  rw [List.filter_filter]
  apply List.filter_congr
  intro s _
  unfold thickSpinKey
  rw [local_conditions_exact support,empty_local_conditions]
  cases conditionsHold cs s <;> simp

def thickRoutedCount (data : ThickMomentData) (cs : SpinConditions) (k : ThickComponentId) : Nat :=
  ((boundedThickCountFold (((cs,data.1.1),data.1.2),data.2)).map fun table=>thickCountLookup table k).getD 0

theorem thick_routed_count_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true) (cs : SpinConditions) (k : ThickComponentId) :
    thickRoutedCount (thickMomentData rs radius keys rows) cs k=(thickSelectedSpins keys radius rows cs k).length := by
  unfold thickRoutedCount
  change ((computedThickCountTable rs radius keys rows cs).map fun table=>thickCountLookup table k).getD 0=_
  rw [computed_thick_count_ready unique cover ready]
  simp only [Option.map_some,Option.getD_some]
  rw [thick_count_run_exact unique cover cs,thick_selected_spins_count]

def thickConditionalSum (data : ThickMomentData) (k : ThickComponentId) (ts : ConditionalPolynomial) : Int :=
  (ts.map fun t=>t.1*(thickRoutedCount data t.2 k:Int)).sum

theorem thick_conditional_sum_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    {k : ThickComponentId} {ts : ConditionalPolynomial}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true)
    (support : polynomialSupported (gridCoarse rows) ts) :
    thickConditionalSum (thickMomentData rs radius keys rows) k ts=
      ((thickSelectedSpins keys radius rows [] k).map (fun s=>conditionalPolynomialValue s ts)).sum := by
  induction ts with
  | nil => simp [thickConditionalSum,conditionalPolynomialValue]
  | cons t ts ih =>
    have one : t.1*(thickRoutedCount (thickMomentData rs radius keys rows) t.2 k:Int)=
        ((thickSelectedSpins keys radius rows [] k).map (fun s=>conditionalTermValue s t)).sum := by
      rw [conditional_term_sum,thick_routed_count_exact unique cover ready,
        thick_selected_condition_filter (support t List.mem_cons_self)]
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    change t.1*(thickRoutedCount _ t.2 k:Int)+thickConditionalSum _ k ts=_
    rw [one,tail]
    have split : (fun s=>conditionalPolynomialValue s (t::ts))=
        fun s=>conditionalTermValue s t+conditionalPolynomialValue s ts := by
      funext s
      rfl
    rw [split,List.sum_map_add]

def thickConditionalZero (data : ThickMomentData) (k : ThickComponentId) (ts : ConditionalPolynomial) : Bool :=
  thickConditionalSum data k (conditionalProduct ts ts)==0

theorem thick_conditional_zero_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    {k : ThickComponentId} {ts : ConditionalPolynomial}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true)
    (support : polynomialSupported (gridCoarse rows) ts) :
    thickConditionalZero (thickMomentData rs radius keys rows) k ts=true↔
      ∀ s∈thickSelectedSpins keys radius rows [] k,conditionalPolynomialValue s ts=0 := by
  unfold thickConditionalZero
  rw [beq_iff_eq,thick_conditional_sum_exact unique cover ready (conditional_product_supported support support)]
  have eq : (thickSelectedSpins keys radius rows [] k).map (fun s=>conditionalPolynomialValue s (conditionalProduct ts ts))=
      (thickSelectedSpins keys radius rows [] k).map (fun s=>(conditionalPolynomialValue s ts)^2) := by
    apply List.map_congr_left
    intro s _
    rw [conditional_product_value,pow_two]
  rw [eq,spin_square_sum_zero]

def thickComponentMoment (rs : Ramps) (radius : Nat) (rows : GridRows) (data : ThickMomentData)
    (k : ThickComponentId) : Option Bool :=
  let range : ScoreRange := (k.2.1+(radius:Int),k.2.2-1-(radius:Int))
  if profileHullUnbroken rs (k.1+range.1) (k.1+range.2) then
    some (thickConditionalZero data k (fineErrorPolynomial rs rows k.1 range))
  else none

theorem thick_component_moment_exact {rs : Ramps} {radius : Nat} {keys : List Int} {rows : GridRows}
    {k : ThickComponentId} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (ready : thickGeometryReady rs radius keys rows=true)
    (hit : thickComponentMoment rs radius rows (thickMomentData rs radius keys rows) k=some o) :
    o=true↔∀ s∈thickSelectedSpins keys radius rows [] k,
      energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
  let range : ScoreRange := (k.2.1+(radius:Int),k.2.2-1-(radius:Int))
  by_cases pass : profileHullUnbroken rs (k.1+range.1) (k.1+range.2)=true
  · have eq : thickConditionalZero (thickMomentData rs radius keys rows) k (fineErrorPolynomial rs rows k.1 range)=o := by
      simpa [thickComponentMoment,range,pass] using hit
    rw [← eq,thick_conditional_zero_exact unique cover ready (fine_error_polynomial_supported rs rows k.1 range)]
    have exact (s : Nat→Int) (mem : s∈thickSelectedSpins keys radius rows [] k) :
        conditionalPolynomialValue s (fineErrorPolynomial rs rows k.1 range)=0↔
          energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
      obtain ⟨m,sel⟩ := List.mem_filter.mp mem
      have valid := labeled_spins_valid _ m
      have h : thickPointComponent (unitFiberRunRadius keys radius (gridFiberVectors rows)) radius
          (fieldRows (gridCoarse rows) s) (fieldRows (gridFine rows) s)=some k := by
        simpa [thickSpinKey,empty_local_conditions] using sel
      obtain ⟨key,_,lo,hi⟩ := thick_point_component_member h
      have target := fine_fiber_target_identity pass lo hi
      have err := fine_error_polynomial_value rs rows k.1 range s valid
      let l := fineFiberTarget rs k.1 range
      change l.1≠0 ∧ l.1*signedProfile rs (k.1+fieldRows (gridFine rows) s)=
        l.2.1*fieldRows (gridFine rows) s+l.2.2 at target
      change conditionalPolynomialValue s (fineErrorPolynomial rs rows k.1 range)=
        l.1*energy (sampledPatch rs (perturbedRows rows)) s-l.2.1*fieldRows (gridFine rows) s-l.2.2 at err
      rw [perturb_field_add,← key]
      constructor
      · intro zero
        apply mul_left_cancel₀ target.1
        linarith only [err,target.2,zero]
      · intro fit
        rw [fit] at err
        linarith only [err,target.2]
    exact ⟨fun all s m=>(exact s m).mp (all s m),fun all s m=>(exact s m).mpr (all s m)⟩
  · simp [thickComponentMoment,range,pass] at hit

#print axioms thick_conditional_zero_exact
#print axioms thick_component_moment_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

