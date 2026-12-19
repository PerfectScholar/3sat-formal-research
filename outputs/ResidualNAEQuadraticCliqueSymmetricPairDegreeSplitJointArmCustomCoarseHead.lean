import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetCoarse

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def customOriginalVectors (f : Int→Int) (bs : Charges) : List JointPoint :=
  pairedVectors f (fun w => w) bs

def customCorrectedVectors (rs : Ramps) (d : Nat×Int) (f : Int→Int) (den num : Int) (bs : Charges) : List JointPoint :=
  pairedVectors f (fun w => den*patchPairValue rs d.2 w-num*w) bs

def CustomFiberFits (rs : Ramps) (d : Nat×Int) (f : Int→Int) (bs : Charges) (q : Int) : Prop :=
  ∀ s : Nat→Int, Ternary s → fieldRows (transformedRows f bs) s=q →
    patchPairValue rs d.2 (fieldRows bs s)=derivativeField rs d bs s

def candidateFiberLine (rs : Ramps) (w : Int) (range : ScoreRange) (samples : FiberSamples) :
    Option (Int×(Int×Int)) :=
  if headIntervalCheck rs w range.1 range.2 then
    let l := headIntervalLine rs w range.1 range.2
    some (1,l.1,l.2)
  else samples.map fun _ => endpointSecant rs w range.1 range.2

theorem candidate_fiber_line_exact {P : Int→Prop} {rs : Ramps} {w : Int} {range : ScoreRange} {samples : FiberSamples}
    (bounds : RangeExact P (some range)) (samplesExact : SamplesExact 2 P samples)
    {l : Int×(Int×Int)} (hit : candidateFiberLine rs w range samples=some l) :
    0<l.1 ∧ ∀ h,P h→ l.1*patchPairValue rs w h=l.2.1*h+l.2.2 := by
  by_cases yes : headIntervalCheck rs w range.1 range.2=true
  · let line := headIntervalLine rs w range.1 range.2
    have eq : (1,line.1,line.2)=l := by simpa [candidateFiberLine,yes,line] using hit
    rw [← eq]
    refine ⟨by change (0:Int)<1; omega,?_⟩
    intro h hh
    have inside := bounds.2.2 h hh
    have value := head_interval_check_sound yes h inside.1 inside.2
    simpa [line,affineAt] using value
  · cases s : samples with
    | none => simp [candidateFiberLine,yes,s] at hit
    | some xs =>
      have eq : endpointSecant rs w range.1 range.2=l := by simpa [candidateFiberLine,yes,s] using hit
      rw [← eq]
      rw [s] at samplesExact
      have order := (bounds.2.2 range.1 bounds.1).2
      exact ⟨endpoint_secant_positive rs w range.1 range.2 order,fun h hh =>
        endpoint_secant_exact rs w range.1 range.2 h (two_samples_endpoints samplesExact bounds h hh)⟩

def customFiberCheck (rs : Ramps) (d : Nat×Int) (f : Int→Int) (cap : Nat) (bs : Charges)
    (samples : FiberSampleTable) (row : Int×Option ScoreRange) : Option Bool :=
  match row.2 with
  | none => some true
  | some range =>
    (candidateFiberLine rs d.2 range (fiberSampleLookup samples row.1)).bind fun l =>
      (cappedScoreRun cap (customCorrectedVectors rs d f l.1 l.2.1 bs)).map fun tab =>
        scoreLookup tab row.1==some (l.2.2,l.2.2)

def customHeadCheck (rs : Ramps) (d : Nat×Int) (f : Int→Int) (bs : Charges) : Option Bool :=
  let cap := coarseHeadCap rs bs
  let vs := customOriginalVectors f bs
  (cappedScoreRun cap vs).bind fun table =>
    let samples := fiberSampleRun 2 (table.map Prod.fst) vs
    mergeDecisions (table.map (customFiberCheck rs d f cap bs samples))

theorem custom_original_actual (f : Int→Int) (bs : Charges) (s : Nat→Int) (valid : Ternary s) :
    pointScore (customOriginalVectors f bs) (fieldRows (transformedRows f bs) s) (fieldRows bs s) := by
  have h := actual_paired_point f (fun w=>w) bs s valid
  rw [transformed_identity] at h
  exact h

theorem custom_original_realized (f : Int→Int) (bs : Charges) (unique : (bs.map Prod.fst).Nodup)
    {q h : Int} (hit : pointScore (customOriginalVectors f bs) q h) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (transformedRows f bs) s ∧ h=fieldRows bs s := by
  obtain ⟨s,valid,a,b⟩ := paired_point_realized f (fun w=>w) bs unique hit
  rw [transformed_identity] at b
  exact ⟨s,valid,a,b⟩

theorem custom_corrected_actual (rs : Ramps) (d : Nat×Int) (f : Int→Int) (den num : Int) (bs : Charges)
    (s : Nat→Int) (valid : Ternary s) :
    pointScore (customCorrectedVectors rs d f den num bs) (fieldRows (transformedRows f bs) s)
      (den*derivativeField rs d bs s-num*fieldRows bs s) := by
  have h := actual_paired_point f (fun w => den*patchPairValue rs d.2 w-num*w) bs s valid
  rw [secant_corrected_field] at h
  exact h

theorem custom_corrected_realized (rs : Ramps) (d : Nat×Int) (f : Int→Int) (den num : Int) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup) {q z : Int} (hit : pointScore (customCorrectedVectors rs d f den num bs) q z) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (transformedRows f bs) s ∧
      z=den*derivativeField rs d bs s-num*fieldRows bs s := by
  obtain ⟨s,valid,key,score⟩ := paired_point_realized f
    (fun w => den*patchPairValue rs d.2 w-num*w) bs unique hit
  rw [secant_corrected_field] at score
  exact ⟨s,valid,key,score⟩

theorem custom_fiber_check_exact {rs : Ramps} {d : Nat×Int} {f : Int→Int} {cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {table : ScoreRangeTable}
    (first : cappedScoreRun cap (customOriginalVectors f bs)=some table)
    (samples : FiberSampleTable) {row : Int×Option ScoreRange} (mem : row∈table)
    (sampleExact : SamplesExact 2 (pointScore (customOriginalVectors f bs) row.1) (fiberSampleLookup samples row.1))
    {out : Bool} (hit : customFiberCheck rs d f cap bs samples row=some out) :
    out=true ↔ CustomFiberFits rs d f bs row.1 := by
  have original := capped_score_run_exact cap (customOriginalVectors f bs) first row.1
  rw [capped_score_row_lookup cap _ first mem] at original
  rcases row with ⟨q, _ | range⟩
  · have eq : true=out := by simpa [customFiberCheck] using hit
    constructor
    · intro _ s valid key
      have actual := custom_original_actual f bs s valid
      rw [key] at actual
      exact False.elim (original _ actual)
    · intro _
      exact eq.symm
  · cases hl : candidateFiberLine rs d.2 range (fiberSampleLookup samples q) with
    | none => simp [customFiberCheck,hl] at hit
    | some l =>
      obtain ⟨positive,line⟩ := candidate_fiber_line_exact original sampleExact hl
      cases h : cappedScoreRun cap (customCorrectedVectors rs d f l.1 l.2.1 bs) with
      | none => simp [customFiberCheck,hl,h] at hit
      | some tab =>
        have eq : (scoreLookup tab q==some (l.2.2,l.2.2))=out := by
          simpa [customFiberCheck,hl,h] using hit
        have corrected := capped_score_run_exact cap _ h q
        obtain ⟨s,valid,key,hfield⟩ := custom_original_realized f bs unique original.1
        have nonempty : ∃ z,pointScore (customCorrectedVectors rs d f l.1 l.2.1 bs) q z := by
          have actual := custom_corrected_actual rs d f l.1 l.2.1 bs s valid
          rw [← key] at actual
          exact ⟨_,actual⟩
        have rangeEq := exact_range_singleton corrected nonempty l.2.2
        have formula (s : Nat→Int) (valid : Ternary s) (key : fieldRows (transformedRows f bs) s=q) :
            l.1*patchPairValue rs d.2 (fieldRows bs s)=l.2.1*fieldRows bs s+l.2.2 := by
          have a := custom_original_actual f bs s valid
          rw [key] at a
          exact line _ a
        rw [← eq,beq_iff_eq,rangeEq]
        constructor
        · intro all s valid key
          have actual := custom_corrected_actual rs d f l.1 l.2.1 bs s valid
          rw [key] at actual
          have value := all _ actual
          have profile := formula s valid key
          apply mul_left_cancel₀ (ne_of_gt positive)
          linarith only [value,profile]
        · intro fit z hz
          obtain ⟨s,valid,key,score⟩ := custom_corrected_realized rs d f l.1 l.2.1 bs unique hz
          have e := fit s valid key.symm
          have profile := formula s valid key.symm
          rw [e] at profile
          linarith only [profile,score]

theorem custom_head_check_exact {rs : Ramps} {d : Nat×Int} {f : Int→Int} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {out : Bool} (hit : customHeadCheck rs d f bs=some out) :
    out=true ↔ HeadFits rs d bs := by
  let cap := coarseHeadCap rs bs
  let vs := customOriginalVectors f bs
  cases first : cappedScoreRun cap vs with
  | none => simp [customHeadCheck,cap,vs,first] at hit
  | some tab =>
    let samples := fiberSampleRun 2 (tab.map Prod.fst) vs
    have merged : mergeDecisions (tab.map (customFiberCheck rs d f cap bs samples))=some out := by
      simpa [customHeadCheck,cap,vs,samples,first] using hit
    have cover : ∀ q∈fieldValues (vs.map Prod.fst),q∈tab.map Prod.fst := by
      intro q h
      obtain ⟨r,hr,eq⟩ := capped_score_row_for_key cap _ first q h
      rw [← eq]
      exact List.mem_map_of_mem hr
    have exactRow {row : Int×Option ScoreRange} (mem : row∈tab) {o : Bool}
        (h : customFiberCheck rs d f cap bs samples row=some o) :
        o=true ↔ CustomFiberFits rs d f bs row.1 :=
      custom_fiber_check_exact unique first samples mem (fiber_sample_run_exact 2 (tab.map Prod.fst) vs cover row.1) h
    constructor
    · intro yes s valid
      have q := actual_field_values (transformedRows f bs) s valid
      rw [← paired_keys f (fun w=>w) bs] at q
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap vs first _ q
      rw [yes] at merged
      have accepted := merged_decisions_true merged _ (List.mem_map_of_mem mem)
      have fit := (exactRow mem accepted).mp rfl
      have eq := fit s valid key.symm
      unfold patchPairValue at eq
      omega
    · intro fit
      cases out with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merged)
        have localFit : CustomFiberFits rs d f bs row.1 := by
          intro s valid _
          have e := fit s valid
          unfold patchPairValue
          omega
        have bad := (exactRow mem negative).mpr localFit
        contradiction

theorem custom_head_first_complete {rs : Ramps} {r : Ramp} {bs : Charges}
    (hr : r∈rs) (mass : 0<r.2) (scale : Nat) (positive : 0<scale) (large : r.1 ≤ scale)
    (f : Int→Int) (bound : ∀ d∈bs, (d.2-(scale:Int)*f d.2).natAbs ≤ scale) (fit : SampleFits rs bs)
    (unique : (bs.map Prod.fst).Nodup) :
    ∃ table,cappedScoreRun (coarseHeadCap rs bs) (customOriginalVectors f bs)=some table := by
  apply capped_score_run_complete
  rw [customOriginalVectors,paired_keys]
  exact quotient_coarse_width hr mass scale positive large f bound fit unique

def firstHeadDecision (xs : List (Option Bool)) : Option Bool :=
  if xs.any (fun x=>x==some false) then some false
  else if xs.any (fun x=>x==some true) then some true else none

theorem first_head_decision_mem {xs : List (Option Bool)} {o : Bool} (hit : firstHeadDecision xs=some o) :
    some o∈xs := by
  unfold firstHeadDecision at hit
  split at hit
  next h =>
    have eq : false=o := Option.some.inj hit
    obtain ⟨x,hx,he⟩ := List.any_eq_true.mp (decide_eq_true_eq.mp h)
    rw [beq_iff_eq.mp he,eq] at hx
    exact hx
  next =>
    split at hit
    next h =>
      have eq : true=o := Option.some.inj hit
      obtain ⟨x,hx,he⟩ := List.any_eq_true.mp (decide_eq_true_eq.mp h)
      rw [beq_iff_eq.mp he,eq] at hx
      exact hx
    next => contradiction

def offsetHeadSearch (rs : Ramps) (d : Nat×Int) (scale : Nat) (bs : Charges) : Option Bool :=
  firstHeadDecision ((offsetCandidates scale bs).map fun k => customHeadCheck rs d (offsetCoeff scale k) bs)

theorem offset_head_search_exact {rs : Ramps} {d : Nat×Int} {scale : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {out : Bool} (hit : offsetHeadSearch rs d scale bs=some out) :
    out=true ↔ HeadFits rs d bs := by
  obtain ⟨k,_,h⟩ := List.mem_map.mp (first_head_decision_mem hit)
  exact custom_head_check_exact unique h

theorem offset_gap_control :
    customHeadCheck [(20,1)] (1,-2) (offsetCoeff 20 4) [(2,-4),(3,35)]=some true ∧
    offsetHeadSearch [(20,1)] (1,-2) 20 [(2,-4),(3,35)]=some true ∧
    coarseHeadWithSecant [(20,1)] (1,-2) 20 [(2,-4),(3,35)]=none := by decide

#print axioms candidate_fiber_line_exact
#print axioms custom_head_check_exact
#print axioms custom_head_first_complete
#print axioms offset_head_search_exact
#print axioms offset_gap_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

