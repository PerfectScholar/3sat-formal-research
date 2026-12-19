import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmOffsetMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHybridFiberMoment

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def offsetHybridCandidate (rs : Ramps) (bs : Charges) (r : Ramp) (offset : Nat) : Option Bool :=
  let scale := max 1 r.1
  let rows := offsetMomentRows scale offset bs
  let cap := coarseHeadCap rs bs
  if 0<r.2 ∧ offset<scale then
    match cappedScoreRun cap (gridFiberVectors rows) with
    | none=>some false
    | some table=>hybridMomentTable rs cap rows table
  else none

theorem offset_hybrid_candidate_exact {rs : Ramps} {bs : Charges} {r : Ramp} {offset : Nat} {o : Bool}
    (hr : r∈rs) (unique : (bs.map Prod.fst).Nodup) (hit : offsetHybridCandidate rs bs r offset=some o) :
    o=true↔SampleFits rs bs := by
  let scale := max 1 r.1
  let rows := offsetMomentRows scale offset bs
  let cap := coarseHeadCap rs bs
  by_cases pass : 0<r.2 ∧ offset<scale
  · cases ready : cappedScoreRun cap (gridFiberVectors rows) with
    | none =>
      have eq : false=o := by simpa [offsetHybridCandidate,scale,rows,cap,pass,ready] using hit
      rw [← eq]
      constructor
      · intro h
        contradiction
      · intro fit
        have bound := offset_moment_carrier_bound hr pass.1 scale offset (by unfold scale; omega)
          (by unfold scale; omega) pass.2 fit unique
        obtain ⟨table,ok⟩ := capped_score_run_complete cap (gridFiberVectors rows) bound
        rw [ready] at ok
        contradiction
    | some table =>
      have result : hybridMomentCheck rs cap cap rows=some o := by
        simpa [hybridMomentCheck,offsetHybridCandidate,scale,rows,cap,pass,ready] using hit
      have nd : (rows.map Prod.fst).Nodup := by rw [offset_moment_labels]; exact unique
      have exact := hybrid_moment_check_exact nd result
      rwa [offset_moment_actual] at exact
  · change (if 0<r.2 ∧ offset<scale then _ else none)=some o at hit
    rw [ite_eq_right pass] at hit
    contradiction

def offsetHybridResults (rs : Ramps) (bs : Charges) : List (Option Bool) :=
  rs.flatMap fun r=>(offsetCandidates (max 1 r.1) bs).map fun offset=>
    offsetHybridCandidate rs bs r offset

def offsetHybridSample (rs : Ramps) (bs : Charges) : Option Bool :=
  match firstHeadDecision (offsetHybridResults rs bs) with
  | some o=>some o
  | none=>offsetMomentSample rs bs

theorem offset_hybrid_result_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈offsetHybridResults rs bs) :
    o=true↔SampleFits rs bs := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨offset,_,eq⟩ := List.mem_map.mp h
  exact offset_hybrid_candidate_exact hr unique eq

theorem offset_hybrid_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : offsetHybridSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  cases h : firstHeadDecision (offsetHybridResults rs bs) with
  | none => exact offset_moment_sample_exact unique (by simpa [offsetHybridSample,h] using hit)
  | some b =>
    have eq : b=o := by simpa [offsetHybridSample,h] using hit
    rw [← eq]
    exact offset_hybrid_result_exact unique (first_head_decision_mem h)

theorem offset_hybrid_preserves {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : offsetMomentSample rs bs=some o) :
    offsetHybridSample rs bs=some o := by
  cases h : firstHeadDecision (offsetHybridResults rs bs) with
  | none => simp [offsetHybridSample,h,hit]
  | some b =>
    have a := offset_moment_sample_exact unique hit
    have c := offset_hybrid_result_exact unique (first_head_decision_mem h)
    have eq : b=o := by
      cases b <;> cases o <;> simp_all
    simp [offsetHybridSample,h,eq]

theorem offset_hybrid_crossing_control :
    offsetMomentCandidate kinkPairRamps kinkPairRows (21,11) 0=none ∧
    offsetHybridCandidate kinkPairRamps kinkPairRows (21,11) 0=some true := by
  let rows := offsetMomentRows 21 0 kinkPairRows
  let cap := coarseHeadCap kinkPairRamps kinkPairRows
  let table : ScoreRangeTable := [(0,some (-20,20)),(21,some (-20,20)),(-21,some (-20,20))]
  have ready : cappedScoreRun cap (gridFiberVectors rows)=some table := by decide
  have pass : table.all (hybridRowReady kinkPairRamps
      (fiberSampleRun cap (table.map Prod.fst) (gridFiberVectors rows)))=true := by decide
  obtain ⟨b,h⟩ := hybrid_moment_complete ready pass
  have hit : offsetHybridCandidate kinkPairRamps kinkPairRows (21,11) 0=some b := by
    simpa [offsetHybridCandidate,hybridMomentCheck,rows,cap,ready] using h
  have out := (offset_hybrid_candidate_exact (by decide) (by decide) hit).mpr kink_pair_exact
  exact ⟨by decide,by simpa [out] using hit⟩

#print axioms offset_hybrid_candidate_exact
#print axioms offset_hybrid_sample_exact
#print axioms offset_hybrid_preserves
#print axioms offset_hybrid_crossing_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

