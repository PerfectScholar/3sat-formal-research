import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalFiberMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberAffine

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev ScaledFineTarget := Int×(Int×Int)

def fineFiberTarget (rs : Ramps) (q : Int) (range : ScoreRange) : ScaledFineTarget :=
  let lo := range.1
  let hi := range.2
  let a := signedProfile rs (q+lo)
  let b := signedProfile rs (q+hi)
  if lo=hi then (1,0,a) else (hi-lo,b-a,hi*a-lo*b)

theorem fine_fiber_target_identity {rs : Ramps} {q lo hi z : Int}
    (pass : profileHullUnbroken rs (q+lo) (q+hi)=true) (low : lo≤z) (high : z≤hi) :
    let l := fineFiberTarget rs q (lo,hi)
    l.1≠0 ∧ l.1*signedProfile rs (q+z)=l.2.1*z+l.2.2 := by
  by_cases same : lo=hi
  · have h : z=lo := by omega
    simp [fineFiberTarget,same,h]
  · have line := unbroken_fine_hull_interpolation pass low high
    simp only [fineFiberTarget,same,ite_false]
    refine ⟨by omega,?_⟩
    linear_combination line

def fineErrorPolynomial (rs : Ramps) (rows : GridRows) (q : Int) (range : ScoreRange) :
    ConditionalPolynomial :=
  let l := fineFiberTarget rs q range
  conditionalScale l.1 (energyConditionTerms (sampledPatch rs (perturbedRows rows)))++
    linearConditionTerms (-l.2.1) (gridFine rows)++[(-l.2.2,[])]

theorem fine_error_polynomial_value (rs : Ramps) (rows : GridRows) (q : Int) (range : ScoreRange)
    (s : Nat→Int) (valid : Ternary s) :
    let l := fineFiberTarget rs q range
    conditionalPolynomialValue s (fineErrorPolynomial rs rows q range)=
      l.1*energy (sampledPatch rs (perturbedRows rows)) s-
        l.2.1*fieldRows (gridFine rows) s-l.2.2 := by
  unfold fineErrorPolynomial
  rw [conditional_value_append,conditional_value_append,conditional_scale_value,
    energy_condition_value _ valid,linear_condition_value _ _ _ valid]
  simp [conditionalPolynomialValue,conditionalTermValue,conditionsHold]
  ring

theorem fine_error_polynomial_supported (rs : Ramps) (rows : GridRows) (q : Int) (range : ScoreRange) :
    polynomialSupported (gridCoarse rows) (fineErrorPolynomial rs rows q range) := by
  have labels := perturb_labels rows
  have actual : ∀ d∈perturbedRows rows,d.1∈(gridCoarse rows).map Prod.fst := by
    intro d mem
    rw [labels.1,← labels.2.2]
    exact List.mem_map_of_mem mem
  have fine : ∀ d∈gridFine rows,d.1∈(gridCoarse rows).map Prod.fst := by
    intro d mem
    rw [labels.1,← labels.2.1]
    exact List.mem_map_of_mem mem
  unfold fineErrorPolynomial
  apply polynomial_supported_append
  · apply polynomial_supported_append
    · exact conditional_scale_supported _ (sampled_condition_supported rs actual)
    · exact linear_condition_supported _ fine
  · intro t mem c bad
    have eq : t=(-((fineFiberTarget rs q range).2.2),[]) := List.mem_singleton.mp mem
    rw [eq] at bad
    contradiction

theorem grid_fiber_keys (rows : GridRows) :
    (gridFiberVectors rows).map Prod.fst=(gridCoarse rows).map Prod.snd := by
  simp [gridFiberVectors,gridCoarse,List.map_map,Function.comp_def]

theorem grid_fiber_actual (rows : GridRows) (s : Nat→Int) (valid : Ternary s) :
    pointScore (gridFiberVectors rows) (fieldRows (gridCoarse rows) s) (fieldRows (gridFine rows) s) := by
  induction rows with
  | nil => simp [gridFiberVectors,gridCoarse,gridFine,fieldRows,pointScore,jointPoints]
  | cons d rows ih =>
    change pointScore (d.2::gridFiberVectors rows)
      (d.2.1*s d.1+fieldRows (gridCoarse rows) s)
      (d.2.2*s d.1+fieldRows (gridFine rows) s)
    apply (point_score_cons d.2 _ _ _).mpr
    rcases valid d.1 with h | h | h
    · apply Or.inr; apply Or.inr
      simpa [h] using ih
    · apply Or.inl
      simpa [h] using ih
    · apply Or.inr; apply Or.inl
      simpa [h] using ih

def fineMomentRowCheck (rs : Ramps) (keys : List Int) (rows : GridRows) (row : Int×Option ScoreRange) :
    Option Bool :=
  match row.2 with
  | none=>some true
  | some range=>
    if profileHullUnbroken rs (row.1+range.1) (row.1+range.2) then
      some (conditionalFiberZero keys (gridCoarse rows) row.1 (fineErrorPolynomial rs rows row.1 range))
    else none

theorem fine_moment_row_exact {rs : Ramps} {keys : List Int} {rows : GridRows} {q : Int}
    {range : Option ScoreRange} {o : Bool}
    (unique : ((gridCoarse rows).map Prod.fst).Nodup)
    (cover : ∀ k∈fieldValues ((gridCoarse rows).map Prod.snd),k∈keys)
    (bounds : RangeExact (pointScore (gridFiberVectors rows) q) range)
    (hit : fineMomentRowCheck rs keys rows (q,range)=some o) :
    o=true↔∀ s∈selectedFiberSpins (gridCoarse rows) [] q,
      energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
  cases range with
  | none =>
    have eq : true=o := by simpa [fineMomentRowCheck] using hit
    rw [← eq]
    constructor
    · intro _ s mem
      obtain ⟨m,key,_⟩ := selected_fiber_spins_mem.mp mem
      have actual := grid_fiber_actual rows s (labeled_spins_valid _ m)
      rw [key] at actual
      exact False.elim (bounds _ actual)
    · intro _
      rfl
  | some range =>
    by_cases pass : profileHullUnbroken rs (q+range.1) (q+range.2)=true
    · have eq : conditionalFiberZero keys (gridCoarse rows) q (fineErrorPolynomial rs rows q range)=o := by
        simpa [fineMomentRowCheck,pass] using hit
      rw [← eq,conditional_fiber_zero_exact unique cover (fine_error_polynomial_supported rs rows q range)]
      have exact (s : Nat→Int) (mem : s∈selectedFiberSpins (gridCoarse rows) [] q) :
          conditionalPolynomialValue s (fineErrorPolynomial rs rows q range)=0↔
            energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
        obtain ⟨m,key,_⟩ := selected_fiber_spins_mem.mp mem
        have valid := labeled_spins_valid _ m
        have actual := grid_fiber_actual rows s valid
        rw [key] at actual
        have lohi := bounds.2.2 _ actual
        have target := fine_fiber_target_identity pass lohi.1 lohi.2
        have err := fine_error_polynomial_value rs rows q range s valid
        let l := fineFiberTarget rs q range
        change l.1≠0 ∧ l.1*signedProfile rs (q+fieldRows (gridFine rows) s)=
          l.2.1*fieldRows (gridFine rows) s+l.2.2 at target
        change conditionalPolynomialValue s (fineErrorPolynomial rs rows q range)=
          l.1*energy (sampledPatch rs (perturbedRows rows)) s-
            l.2.1*fieldRows (gridFine rows) s-l.2.2 at err
        rw [perturb_field_add,key]
        constructor
        · intro zero
          apply mul_left_cancel₀ target.1
          linarith only [err,target.2,zero]
        · intro fit
          rw [fit] at err
          linarith only [err,target.2]
      exact ⟨fun all s m=>(exact s m).mp (all s m),fun all s m=>(exact s m).mpr (all s m)⟩
    · simp [fineMomentRowCheck,pass] at hit

def fineMomentCheck (rs : Ramps) (cap : Nat) (rows : GridRows) : Option Bool :=
  (cappedScoreRun cap (gridFiberVectors rows)).bind fun table=>
    mergeDecisions (table.map (fineMomentRowCheck rs (table.map Prod.fst) rows))

theorem fine_moment_check_exact {rs : Ramps} {cap : Nat} {rows : GridRows} {o : Bool}
    (unique : (rows.map Prod.fst).Nodup) (hit : fineMomentCheck rs cap rows=some o) :
    o=true↔SampleFits rs (perturbedRows rows) := by
  let vs := gridFiberVectors rows
  have nd : ((gridCoarse rows).map Prod.fst).Nodup := by rwa [(perturb_labels rows).1]
  cases ready : cappedScoreRun cap vs with
  | none => simp [fineMomentCheck,vs,ready] at hit
  | some table =>
    let keys := table.map Prod.fst
    let checker := fineMomentRowCheck rs keys rows
    have merge : mergeDecisions (table.map checker)=some o := by
      simpa [fineMomentCheck,vs,ready,keys,checker] using hit
    have cover : ∀ k∈fieldValues ((gridCoarse rows).map Prod.snd),k∈keys := by
      rw [← grid_fiber_keys]
      exact capped_score_keys_cover ready
    have rowExact (row : Int×Option ScoreRange) (mem : row∈table) {b : Bool} (decided : checker row=some b) :
        b=true↔∀ s∈selectedFiberSpins (gridCoarse rows) [] row.1,
          energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
      have bounds := capped_score_run_exact cap vs ready row.1
      rw [capped_score_row_lookup cap vs ready mem] at bounds
      exact fine_moment_row_exact nd cover bounds decided
    constructor
    · intro yes s valid
      obtain ⟨t,tm,same⟩ := labeled_spins_realize (gridCoarse rows) nd s valid
      let q := fieldRows (gridCoarse rows) t
      have reach := cover q (actual_field_values (gridCoarse rows) t (labeled_spins_valid _ tm))
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap vs ready q
        (by rw [grid_fiber_keys]; exact actual_field_values _ _ (labeled_spins_valid _ tm))
      rw [yes] at merge
      have pass := merged_decisions_true merge _ (List.mem_map_of_mem mem)
      have chosen : t∈selectedFiberSpins (gridCoarse rows) [] row.1 := by
        apply selected_fiber_spins_mem.mpr
        refine ⟨tm,key.symm,?_⟩
        apply List.all_eq_true.mpr
        intro d _
        rfl
      have fit := (rowExact row mem pass).mp rfl t chosen
      have agrees (d : Nat×Int) (hd : d∈perturbedRows rows) : t d.1=s d.1 := by
        obtain ⟨e,em,rfl⟩ := List.mem_map.mp hd
        exact same (e.1,e.2.1) (List.mem_map_of_mem em)
      rw [sampled_patch_agrees rs _ agrees,field_agrees _ agrees] at fit
      exact fit
    · intro fit
      cases o with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merge)
        have localFit : ∀ s∈selectedFiberSpins (gridCoarse rows) [] row.1,
            energy (sampledPatch rs (perturbedRows rows)) s=signedProfile rs (fieldRows (perturbedRows rows) s) := by
          intro s mem
          exact fit s (labeled_spins_valid _ (selected_fiber_spins_mem.mp mem).1)
        have bad := (rowExact row mem negative).mpr localFit
        contradiction

theorem fine_moment_complete_hull {rs : Ramps} {cap : Nat} {rows : GridRows}
    (passed : fineHullCheck rs cap rows=some true) :
    ∃ o,fineMomentCheck rs cap rows=some o := by
  let vs := gridFiberVectors rows
  cases ready : cappedScoreRun cap vs with
  | none => simp [fineHullCheck,vs,ready] at passed
  | some table =>
    have all : table.all (fineHullRowCheck rs)=true := by simpa [fineHullCheck,vs,ready] using passed
    let check := fineMomentRowCheck rs (table.map Prod.fst) rows
    let decisions := table.map check
    have total : ∀ x∈decisions,∃ b,x=some b := by
      intro x mem
      obtain ⟨row,hm,rfl⟩ := List.mem_map.mp mem
      have checked := List.all_eq_true.mp all row hm
      cases h : row.2 with
      | none => exact ⟨true,by simp [check,fineMomentRowCheck,h]⟩
      | some range =>
        have pass : profileHullUnbroken rs (row.1+range.1) (row.1+range.2)=true := by
          simpa [fineHullRowCheck,h] using checked
        exact ⟨conditionalFiberZero (table.map Prod.fst) (gridCoarse rows) row.1 (fineErrorPolynomial rs rows row.1 range),
          by simp [check,fineMomentRowCheck,h,pass]⟩
    by_cases no : decisions.any (fun x=>x==some false)=true
    · exact ⟨false,by simp [fineMomentCheck,vs,ready,mergeDecisions,decisions,check,no]⟩
    · have yes : decisions.all (fun x=>x==some true)=true := by
        apply List.all_eq_true.mpr
        intro x mem
        obtain ⟨b,rfl⟩ := total x mem
        cases b with
        | true => rfl
        | false =>
          exfalso
          exact no (List.any_eq_true.mpr ⟨some false,mem,by decide⟩)
      exact ⟨true,by simp [fineMomentCheck,vs,ready,mergeDecisions,decisions,check,no,yes]⟩

theorem fine_moment_complete_fit {rs : Ramps} {cap : Nat} {rows : GridRows}
    (unique : (rows.map Prod.fst).Nodup) (passed : fineHullCheck rs cap rows=some true)
    (fit : SampleFits rs (perturbedRows rows)) : fineMomentCheck rs cap rows=some true := by
  obtain ⟨o,hit⟩ := fine_moment_complete_hull passed
  have eq := (fine_moment_check_exact unique hit).mpr fit
  rwa [eq] at hit

theorem kink_pair_fine_moment_controls :
    fineMomentCheck kinkPairRamps 5 [(0,20,0),(1,20,1)]=some true ∧
    fineMomentCheck kinkPairRamps 5 [(0,21,-1),(1,21,0)]=some true := by
  exact ⟨fine_moment_complete_fit (by decide) kink_pair_fine_hull_controls.1 kink_pair_exact,
    fine_moment_complete_fit (by decide) kink_pair_fine_hull_controls.2 kink_pair_exact⟩

#print axioms fine_moment_complete_hull
#print axioms fine_fiber_target_identity
#print axioms fine_moment_row_exact
#print axioms fine_moment_check_exact
#print axioms kink_pair_fine_moment_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
