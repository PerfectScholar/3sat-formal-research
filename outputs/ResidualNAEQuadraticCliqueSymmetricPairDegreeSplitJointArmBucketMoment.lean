import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketPlanValidity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def clusterMomentCheck (rs : Ramps) (bs : Charges) (cs : List RoundCluster) : Option Bool :=
  let active := activeRoundClusters rs cs
  if gapMatchingValid bs (roundClusterPairs active) then
    fineMomentCheck rs (coarseHeadCap rs bs) (clusterRoundRows bs active)
  else none

theorem cluster_moment_check_exact {rs : Ramps} {bs : Charges} {cs : List RoundCluster} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : clusterMomentCheck rs bs cs=some o) :
    o=true↔SampleFits rs bs := by
  let active := activeRoundClusters rs cs
  by_cases passed : gapMatchingValid bs (roundClusterPairs active)=true
  · have eq : fineMomentCheck rs (coarseHeadCap rs bs) (clusterRoundRows bs active)=some o := by
      simpa [clusterMomentCheck,active,passed] using hit
    exact (fine_moment_check_exact (cluster_round_labels unique passed) eq).trans
      (sample_fit_perm (rs:=rs) (cluster_round_perm unique passed))
  · simp [clusterMomentCheck,active,passed] at hit

def bucketMomentCandidate (rs : Ramps) (bs : Charges) (width offset : Nat) (median : Bool) : Option Bool :=
  clusterMomentCheck rs bs (bucketRoundPlan bs width offset median)

def bucketMomentResults (rs : Ramps) (bs : Charges) : List (Option Bool) :=
  rs.flatMap fun r=>(bucketRoundOffsets bs r.1).flatMap fun offset=>
    [bucketMomentCandidate rs bs r.1 offset true,bucketMomentCandidate rs bs r.1 offset false]

def bucketMomentSample (rs : Ramps) (bs : Charges) : Option Bool :=
  match firstHeadDecision (bucketMomentResults rs bs) with
  | some o=>some o
  | none=>bucketRoundSample rs bs

theorem bucket_moment_result_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈bucketMomentResults rs bs) :
    o=true↔SampleFits rs bs := by
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨offset,_,hm⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with eq | eq
  · exact cluster_moment_check_exact unique eq.symm
  · exact cluster_moment_check_exact unique eq.symm

theorem bucket_moment_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : bucketMomentSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  cases h : firstHeadDecision (bucketMomentResults rs bs) with
  | none =>
    exact bucket_round_sample_exact unique (by simpa [bucketMomentSample,h] using hit)
  | some b =>
    have eq : b=o := by simpa [bucketMomentSample,h] using hit
    rw [← eq]
    exact bucket_moment_result_exact unique (first_head_decision_mem h)

theorem bucket_moment_sample_preserves {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (hit : bucketRoundSample rs bs=some true) :
    bucketMomentSample rs bs=some true := by
  cases h : firstHeadDecision (bucketMomentResults rs bs) with
  | none => simp [bucketMomentSample,h,hit]
  | some b =>
    have fit := (bucket_round_sample_exact unique hit).mp rfl
    have eq := (bucket_moment_result_exact unique (first_head_decision_mem h)).mpr fit
    simp [bucketMomentSample,h,eq]

theorem kink_pair_bucket_moment_decides :
    bucketMomentCandidate kinkPairRamps kinkPairRows 10 0 true=some true := by
  have valid := active_bucket_plan_valid kinkPairRamps (bs:=kinkPairRows) (by decide) 10 0 true
  have rows : clusterRoundRows kinkPairRows
      (activeRoundClusters kinkPairRamps (bucketRoundPlan kinkPairRows 10 0 true))=
      [(0,21,-1),(1,21,0)] := by decide
  unfold bucketMomentCandidate clusterMomentCheck
  rw [ite_eq_left valid,rows]
  exact fine_moment_complete_fit (by decide) (by decide) kink_pair_exact

#print axioms cluster_moment_check_exact
#print axioms bucket_moment_sample_exact
#print axioms bucket_moment_sample_preserves
#print axioms kink_pair_bucket_moment_decides

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
