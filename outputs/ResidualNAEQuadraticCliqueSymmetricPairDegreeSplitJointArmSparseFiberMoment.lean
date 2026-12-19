import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSparseFiberCarrier

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

theorem conditional_fiber_sum_relevant {keys : List Int} {bs : Charges} {q : Int} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (cover : RelevantCountKeys keys bs q)
    (support : polynomialSupported bs ts) :
    conditionalFiberSum keys bs q ts=
      ((selectedFiberSpins bs [] q).map (fun s=>conditionalPolynomialValue s ts)).sum := by
  induction ts with
  | nil => simp [conditionalFiberSum,conditionalPolynomialValue]
  | cons t ts ih =>
    have one : t.1*(computedFiberCount keys t.2 bs q:Int)=
        ((selectedFiberSpins bs [] q).map (fun s=>conditionalTermValue s t)).sum := by
      rw [conditional_term_sum,computed_fiber_count_correct,fiber_count_relevant_exact keys t.2 bs unique q cover]
      unfold exactFiberCount
      rw [selected_fiber_condition_filter (support t List.mem_cons_self)]
    have tail := ih (fun a h=>support a (List.mem_cons_of_mem _ h))
    change t.1*(computedFiberCount keys t.2 bs q:Int)+conditionalFiberSum keys bs q ts=_
    rw [one,tail]
    have split : (fun s=>conditionalPolynomialValue s (t::ts))=
        fun s=>conditionalTermValue s t+conditionalPolynomialValue s ts := by
      funext s
      rfl
    rw [split,List.sum_map_add]

theorem conditional_fiber_zero_relevant {keys : List Int} {bs : Charges} {q : Int} {ts : ConditionalPolynomial}
    (unique : (bs.map Prod.fst).Nodup) (cover : RelevantCountKeys keys bs q)
    (support : polynomialSupported bs ts) :
    conditionalFiberZero keys bs q ts=true↔
      ∀ s∈selectedFiberSpins bs [] q,conditionalPolynomialValue s ts=0 := by
  unfold conditionalFiberZero
  rw [beq_iff_eq,conditional_fiber_sum_relevant unique cover (conditional_product_supported support support)]
  have eq : (selectedFiberSpins bs [] q).map (fun s=>conditionalPolynomialValue s (conditionalProduct ts ts))=
      (selectedFiberSpins bs [] q).map (fun s=>(conditionalPolynomialValue s ts)^2) := by
    apply List.map_congr_left
    intro s _
    rw [conditional_product_value,pow_two]
  rw [eq,spin_square_sum_zero]

theorem labeled_spins_label_eq {as bs : Charges} (h : as.map Prod.fst=bs.map Prod.fst) :
    labeledSpins as=labeledSpins bs := by
  induction as generalizing bs with
  | nil =>
    cases bs <;> simp_all [labeledSpins]
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.map_cons,List.cons.injEq] at h
      simp only [labeledSpins,ih h.2,h.1]

theorem empty_local_conditions (bs : Charges) (s : Nat→Int) : localSpinConditions bs [] s=true := by
  exact List.all_eq_true.mpr (fun d _=>rfl)

def sparseErrorTerms (rs : Ramps) (rows : GridRows) (q z : Int) : ConditionalPolynomial :=
  energyConditionTerms (sampledPatch rs (perturbedRows rows))++[(-signedProfile rs (q+z),[])]

theorem sparse_error_value (rs : Ramps) (rows : GridRows) (q z : Int) (s : Nat→Int)
    (valid : Ternary s) :
    conditionalPolynomialValue s (sparseErrorTerms rs rows q z)=
      energy (sampledPatch rs (perturbedRows rows)) s-signedProfile rs (q+z) := by
  unfold sparseErrorTerms
  rw [conditional_value_append,energy_condition_value _ valid]
  simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold]
  ring

theorem sparse_error_supported (rs : Ramps) (rows : GridRows) (a q z : Int) :
    polynomialSupported (sparsePackedRows a rows) (sparseErrorTerms rs rows q z) := by
  have actual : ∀ d∈perturbedRows rows,d.1∈(sparsePackedRows a rows).map Prod.fst := by
    intro d mem
    rw [sparse_packed_labels,(perturb_labels rows).1,← (perturb_labels rows).2.2]
    exact List.mem_map_of_mem mem
  exact polynomial_supported_append (sampled_condition_supported rs actual) (by
    intro t h
    simp only [List.mem_singleton] at h
    subst t
    intro c hc
    simp at hc)

theorem sparse_selected_exact (rows : GridRows) {q z : Int}
    (zbound : z.natAbs≤jointRadius (gridFiberVectors rows)) (s : Nat→Int) :
    let a := sparseRadix (jointRadius (gridFiberVectors rows))
    s∈selectedFiberSpins (sparsePackedRows a rows) [] (sparsePack a (q,z)) ↔
      s∈selectedFiberSpins (gridCoarse rows) [] q ∧ fieldRows (gridFine rows) s=z := by
  let a := sparseRadix (jointRadius (gridFiberVectors rows))
  change s∈selectedFiberSpins (sparsePackedRows a rows) [] (sparsePack a (q,z)) ↔ _
  simp only [selected_fiber_spins_mem,empty_local_conditions,and_true]
  rw [labeled_spins_label_eq (sparse_packed_labels a rows),sparse_packed_field]
  constructor
  · rintro ⟨mem,eq⟩
    have pt := grid_fiber_actual rows s (labeled_spins_valid _ mem)
    have bound := (joint_point_radius _ pt).2
    have dist := Int.natAbs_add_le (fieldRows (gridFine rows) s) (-z)
    rw [Int.natAbs_neg,← sub_eq_add_neg] at dist
    have width : (fieldRows (gridFine rows) s-z).natAbs<a.natAbs := by
      simp [a,sparseRadix]
      omega
    obtain ⟨p1,p2⟩ := sparse_pack_injective width eq
    exact ⟨⟨mem,p1⟩,p2⟩
  · rintro ⟨⟨mem,h⟩,j⟩
    exact ⟨mem,by rw [h,j]⟩

def sparseMomentPoint (rs : Ramps) (carrier : List Int) (rows : GridRows) (q z : Int) : Bool :=
  let a := sparseRadix (jointRadius (gridFiberVectors rows))
  conditionalFiberZero carrier (sparsePackedRows a rows) (sparsePack a (q,z)) (sparseErrorTerms rs rows q z)

theorem sparse_moment_point_exact {rs : Ramps} {cap : Nat} {keys carrier : List Int}
    {rows : GridRows} {q z : Int} {xs : List Int}
    (unique : ((gridCoarse rows).map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (includes : ∀ a∈sparseCarrierKeys cap keys (sparseRadix (jointRadius (gridFiberVectors rows))) (gridFiberVectors rows),a∈carrier)
    (hit : fiberSampleLookup (fiberSampleRun cap keys (gridFiberVectors rows)) q=some xs)
    (zm : z∈xs) :
    sparseMomentPoint rs carrier rows q z=true↔
      ∀ s∈selectedFiberSpins (gridCoarse rows) [] q,fieldRows (gridFine rows) s=z →
        energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
  let a := sparseRadix (jointRadius (gridFiberVectors rows))
  have sm := fiber_sample_run_exact cap keys (gridFiberVectors rows) cover q
  rw [hit] at sm
  have reach := (sm.2.2 z).mp zm
  have bound := (joint_point_radius _ reach).2
  have relevant := sparse_count_cover cover includes q z xs hit (by omega : z.natAbs+jointRadius (gridFiberVectors rows)≤2*jointRadius (gridFiberVectors rows))
  have nd : ((sparsePackedRows a rows).map Prod.fst).Nodup := by rwa [sparse_packed_labels]
  unfold sparseMomentPoint
  rw [conditional_fiber_zero_relevant nd relevant (sparse_error_supported rs rows a q z)]
  have eval (s : Nat→Int) (mem : s∈selectedFiberSpins (gridCoarse rows) [] q)
      (fine : fieldRows (gridFine rows) s=z) :
      conditionalPolynomialValue s (sparseErrorTerms rs rows q z)=0↔
        energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
    obtain ⟨m,key,_⟩ := selected_fiber_spins_mem.mp mem
    rw [sparse_error_value _ _ _ _ _ (labeled_spins_valid _ m),perturb_field_add,key,fine,sub_eq_zero]
  constructor
  · intro all s mem fine
    exact (eval s mem fine).mp (all s ((sparse_selected_exact rows bound s).mpr ⟨mem,fine⟩))
  · intro all s mem
    obtain ⟨h,fine⟩ := (sparse_selected_exact rows bound s).mp mem
    exact (eval s h fine).mpr (all s h fine)

def sparseMomentRow (rs : Ramps) (carrier : List Int) (rows : GridRows) (q : Int) (samples : FiberSamples) : Option Bool :=
  samples.map fun zs=>zs.all (sparseMomentPoint rs carrier rows q)

theorem sparse_moment_row_exact {rs : Ramps} {cap : Nat} {keys carrier : List Int}
    {rows : GridRows} {q : Int} {samples : FiberSamples} {o : Bool}
    (unique : ((gridCoarse rows).map Prod.fst).Nodup)
    (cover : ∀ q∈fieldValues ((gridFiberVectors rows).map Prod.fst),q∈keys)
    (includes : ∀ a∈sparseCarrierKeys cap keys (sparseRadix (jointRadius (gridFiberVectors rows))) (gridFiberVectors rows),a∈carrier)
    (samplesEq : fiberSampleLookup (fiberSampleRun cap keys (gridFiberVectors rows)) q=samples)
    (hit : sparseMomentRow rs carrier rows q samples=some o) :
    o=true↔∀ s∈selectedFiberSpins (gridCoarse rows) [] q,
      energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
  cases samples with
  | none => simp [sparseMomentRow] at hit
  | some xs =>
    have eq : xs.all (sparseMomentPoint rs carrier rows q)=o := by simpa [sparseMomentRow] using hit
    rw [← eq,List.all_eq_true]
    constructor
    · intro every s mem
      obtain ⟨m,key,_⟩ := selected_fiber_spins_mem.mp mem
      have pt := grid_fiber_actual rows s (labeled_spins_valid _ m)
      rw [key] at pt
      have sm := fiber_sample_run_exact cap keys (gridFiberVectors rows) cover q
      rw [samplesEq] at sm
      have hz := (sm.2.2 _).mpr pt
      exact (sparse_moment_point_exact unique cover includes samplesEq hz).mp (every _ hz) s mem rfl
    · intro all z hz
      exact (sparse_moment_point_exact unique cover includes samplesEq hz).mpr (fun s mem _=>all s mem)

#print axioms conditional_fiber_zero_relevant
#print axioms sparse_selected_exact
#print axioms sparse_moment_point_exact
#print axioms sparse_moment_row_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

