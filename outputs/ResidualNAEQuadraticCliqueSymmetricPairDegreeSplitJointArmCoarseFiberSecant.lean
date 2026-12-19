import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamples

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def secantCorrectedVectors (rs : Ramps) (d : Nat×Int) (t : Nat) (den num : Int) (bs : Charges) : List JointPoint :=
  pairedVectors (fun w => w/(t:Int)) (fun w => den*patchPairValue rs d.2 w-num*w) bs

theorem secant_corrected_field (rs : Ramps) (d : Nat×Int) (den num : Int) (bs : Charges) (s : Nat→Int) :
    fieldRows (transformedRows (fun w => den*patchPairValue rs d.2 w-num*w) bs) s=
      den*derivativeField rs d bs s-num*fieldRows bs s := by
  induction bs with
  | nil => simp [transformedRows,derivativeField,derivativeRows,fieldRows]
  | cons e bs ih =>
    change (den*patchPairValue rs d.2 e.2-num*e.2)*s e.1+fieldRows
      (transformedRows (fun w => den*patchPairValue rs d.2 w-num*w) bs) s=
      den*(patchPairValue rs d.2 e.2*s e.1+derivativeField rs d bs s)-
      num*(e.2*s e.1+fieldRows bs s)
    rw [ih]
    ring

theorem secant_vector_actual (rs : Ramps) (d : Nat×Int) (t : Nat) (den num : Int) (bs : Charges)
    (s : Nat→Int) (valid : Ternary s) :
    pointScore (secantCorrectedVectors rs d t den num bs) (fieldRows (roundedCoarse t bs) s)
      (den*derivativeField rs d bs s-num*fieldRows bs s) := by
  have h := actual_paired_point (fun w => w/(t:Int)) (fun w => den*patchPairValue rs d.2 w-num*w) bs s valid
  rw [secant_corrected_field] at h
  exact h

theorem secant_vector_realized (rs : Ramps) (d : Nat×Int) (t : Nat) (den num : Int) (bs : Charges)
    (unique : (bs.map Prod.fst).Nodup) {q z : Int} (hit : pointScore (secantCorrectedVectors rs d t den num bs) q z) :
    ∃ s : Nat→Int, Ternary s ∧ q=fieldRows (roundedCoarse t bs) s ∧
      z=den*derivativeField rs d bs s-num*fieldRows bs s := by
  obtain ⟨s,valid,key,score⟩ := paired_point_realized (fun w => w/(t:Int))
    (fun w => den*patchPairValue rs d.2 w-num*w) bs unique hit
  rw [secant_corrected_field] at score
  exact ⟨s,valid,key,score⟩

def fiberSecantCheck (rs : Ramps) (d : Nat×Int) (t cap : Nat) (bs : Charges)
    (samples : FiberSampleTable) (row : Int×Option ScoreRange) : Option Bool :=
  match row.2 with
  | none => some true
  | some range =>
    (fiberSampleLookup samples row.1).bind fun _ =>
      let l := endpointSecant rs d.2 range.1 range.2
      (cappedScoreRun cap (secantCorrectedVectors rs d t l.1 l.2.1 bs)).map fun tab =>
        scoreLookup tab row.1==some (l.2.2,l.2.2)

theorem fiber_secant_check_exact {rs : Ramps} {d : Nat×Int} {t cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {table : ScoreRangeTable}
    (first : cappedScoreRun cap (coarseOriginalVectors t bs)=some table)
    (samples : FiberSampleTable) {row : Int×Option ScoreRange} (mem : row∈table)
    (sampleExact : SamplesExact 2 (pointScore (coarseOriginalVectors t bs) row.1) (fiberSampleLookup samples row.1))
    {out : Bool} (hit : fiberSecantCheck rs d t cap bs samples row=some out) :
    out=true ↔ FiberHeadFits rs d t bs row.1 := by
  have original := capped_score_run_exact cap (coarseOriginalVectors t bs) first row.1
  rw [capped_score_row_lookup cap _ first mem] at original
  rcases row with ⟨q, _ | range⟩
  · have eq : true=out := by simpa [fiberSecantCheck] using hit
    constructor
    · intro _ s valid key
      have actual := original_vector_actual t bs s valid
      rw [key] at actual
      exact False.elim (original _ actual)
    · intro _
      exact eq.symm
  · let l := endpointSecant rs d.2 range.1 range.2
    cases hs : fiberSampleLookup samples q with
    | none => simp [fiberSecantCheck,hs] at hit
    | some xs =>
      rw [hs] at sampleExact
      cases h : cappedScoreRun cap (secantCorrectedVectors rs d t l.1 l.2.1 bs) with
      | none =>
        have bad : fiberSecantCheck rs d t cap bs samples (q,some range)=none := by
          simp [fiberSecantCheck,hs,l,h]
        rw [bad] at hit
        contradiction
      | some tab =>
        have eq : (scoreLookup tab q==some (l.2.2,l.2.2))=out := by
          simpa [fiberSecantCheck,hs,l,h] using hit
        have corrected := capped_score_run_exact cap _ h q
        have ordered := (original.2.2 range.1 original.1).2
        have pos := endpoint_secant_positive rs d.2 range.1 range.2 ordered
        obtain ⟨s,valid,key,hfield⟩ := original_vector_realized t bs unique original.1
        have nonempty : ∃ z,pointScore (secantCorrectedVectors rs d t l.1 l.2.1 bs) q z := by
          have actual := secant_vector_actual rs d t l.1 l.2.1 bs s valid
          rw [← key] at actual
          exact ⟨_,actual⟩
        have rangeEq := exact_range_singleton corrected nonempty l.2.2
        have secant (s : Nat→Int) (valid : Ternary s) (key : fieldRows (roundedCoarse t bs) s=q) :
            l.1*patchPairValue rs d.2 (fieldRows bs s)=l.2.1*fieldRows bs s+l.2.2 := by
          have a := original_vector_actual t bs s valid
          rw [key] at a
          have endpoint := two_samples_endpoints sampleExact original _ a
          exact endpoint_secant_exact rs d.2 range.1 range.2 _ endpoint
        rw [← eq,beq_iff_eq,rangeEq]
        constructor
        · intro all s valid key
          have actual := secant_vector_actual rs d t l.1 l.2.1 bs s valid
          rw [key] at actual
          have value := all _ actual
          have profile := secant s valid key
          apply mul_left_cancel₀ (show l.1≠0 by exact ne_of_gt pos)
          linarith only [value,profile]
        · intro fit z hz
          obtain ⟨s,valid,key,score⟩ := secant_vector_realized rs d t l.1 l.2.1 bs unique hz
          have a := fit s valid key.symm
          have profile := secant s valid key.symm
          rw [a] at profile
          linarith only [profile,score]

def fiberHeadWithSecant (rs : Ramps) (d : Nat×Int) (t cap : Nat) (bs : Charges)
    (samples : FiberSampleTable) (row : Int×Option ScoreRange) : Option Bool :=
  (fiberHeadCheck rs d t cap bs row).orElse fun _ => fiberSecantCheck rs d t cap bs samples row

def coarseHeadWithSecant (rs : Ramps) (d : Nat×Int) (t : Nat) (bs : Charges) : Option Bool :=
  let cap := coarseHeadCap rs bs
  let vs := coarseOriginalVectors t bs
  (cappedScoreRun cap vs).bind fun table =>
    let samples := fiberSampleRun 2 (table.map Prod.fst) vs
    mergeDecisions (table.map (fiberHeadWithSecant rs d t cap bs samples))

theorem fiber_head_with_secant_exact {rs : Ramps} {d : Nat×Int} {t cap : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {table : ScoreRangeTable}
    (first : cappedScoreRun cap (coarseOriginalVectors t bs)=some table)
    {row : Int×Option ScoreRange} (mem : row∈table) {out : Bool}
    (hit : fiberHeadWithSecant rs d t cap bs (fiberSampleRun 2 (table.map Prod.fst) (coarseOriginalVectors t bs)) row=some out) :
    out=true ↔ FiberHeadFits rs d t bs row.1 := by
  have cover : ∀ q∈fieldValues ((coarseOriginalVectors t bs).map Prod.fst),q∈table.map Prod.fst := by
    intro q h
    obtain ⟨r,hr,eq⟩ := capped_score_row_for_key cap _ first q h
    rw [← eq]
    exact List.mem_map_of_mem hr
  have exact := fiber_sample_run_exact 2 (table.map Prod.fst) (coarseOriginalVectors t bs) cover row.1
  cases h : fiberHeadCheck rs d t cap bs row with
  | none =>
    have secant : fiberSecantCheck rs d t cap bs (fiberSampleRun 2 (table.map Prod.fst) (coarseOriginalVectors t bs)) row=some out := by
      simpa [fiberHeadWithSecant,h] using hit
    exact fiber_secant_check_exact unique first _ mem exact secant
  | some b =>
    have eq : b=out := by simpa [fiberHeadWithSecant,h] using hit
    rw [← eq]
    exact fiber_head_check_exact unique first mem h

theorem coarse_head_with_secant_exact {rs : Ramps} {d : Nat×Int} {t : Nat} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) {out : Bool} (hit : coarseHeadWithSecant rs d t bs=some out) :
    out=true ↔ HeadFits rs d bs := by
  let cap := coarseHeadCap rs bs
  let vs := coarseOriginalVectors t bs
  cases first : cappedScoreRun cap vs with
  | none => simp [coarseHeadWithSecant,cap,vs,first] at hit
  | some tab =>
    let samples := fiberSampleRun 2 (tab.map Prod.fst) vs
    have merged : mergeDecisions (tab.map (fiberHeadWithSecant rs d t cap bs samples))=some out := by
      simpa [coarseHeadWithSecant,cap,vs,samples,first] using hit
    constructor
    · intro yes s valid
      have q := actual_field_values (roundedCoarse t bs) s valid
      rw [← original_vectors_keys t bs] at q
      obtain ⟨row,mem,key⟩ := capped_score_row_for_key cap _ first _ q
      rw [yes] at merged
      have accepted := merged_decisions_true merged _ (List.mem_map_of_mem mem)
      have fit := (fiber_head_with_secant_exact unique first mem accepted).mp rfl
      have eq := fit s valid key.symm
      unfold patchPairValue at eq
      omega
    · intro fit
      cases out with
      | true => rfl
      | false =>
        obtain ⟨row,mem,negative⟩ := List.mem_map.mp (merged_decisions_false merged)
        have localFit : FiberHeadFits rs d t bs row.1 := by
          intro s valid _
          have e := fit s valid
          unfold patchPairValue
          omega
        have bad := (fiber_head_with_secant_exact unique first mem negative).mpr localFit
        contradiction

theorem coarse_secant_gap_control :
    coarseHeadWithSecant [(3,3),(9,3)] (1,1) 3 [(2,5),(3,6)]=some true ∧
    coarseHeadCheck [(3,3),(9,3)] (1,1) 3 [(2,5),(3,6)]=none ∧
    coarseHeadWithSecant [(8,1),(24,1),(40,2)] (1,20) 8 [(2,17),(3,18)]=some false := by decide

theorem coarse_secant_three_field_control :
    SampleFits [(20,1)] [(1,-2),(2,-4),(3,35)] ∧
      coarseHeadWithSecant [(20,1)] (1,-2) 20 [(2,-4),(3,35)]=none := by
  refine ⟨packed_chain_sound (by decide)
    (by decide : packedChainCheck [(20,1)] 100 [(1,-2),(2,-4),(3,35)]=true),by decide⟩

#print axioms fiber_secant_check_exact
#print axioms coarse_head_with_secant_exact
#print axioms coarse_secant_gap_control
#print axioms coarse_secant_three_field_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

