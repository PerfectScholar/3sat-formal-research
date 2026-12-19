import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMirrorMatchingValidity

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

set_option maxHeartbeats 3500000

def activeBucketPairs (rs : Ramps) (bs : Charges) (width offset key : Nat) : List GapPair :=
  zeroGapPairs rs (mirrorGapMatching (bucketRows bs width offset key))

theorem bucket_rows_labels {bs : Charges} (unique : (bs.map Prod.fst).Nodup) (width offset key : Nat) :
    ((bucketRows bs width offset key).map Prod.fst).Nodup :=
  (List.filter_sublist.map Prod.fst).nodup unique

theorem active_bucket_pairs_valid (rs : Ramps) {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (width offset key : Nat) :
    gapMatchingValid (bucketRows bs width offset key) (activeBucketPairs rs bs width offset key)=true :=
  gap_matching_filter_valid (mirror_matching_valid _ (bucket_rows_labels unique width offset key)) _

theorem active_bucket_pairs_included (rs : Ramps) {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    {width offset key : Nat} {d : Nat×Int} (mem : d∈matchingRows (activeBucketPairs rs bs width offset key)) :
    d∈bs ∧ magnitudeBucket width offset d=key := by
  have pass := active_bucket_pairs_valid rs unique width offset key
  simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at pass
  have used := List.mem_filter.mp (pass.2 d mem)
  exact ⟨used.1,beq_iff_eq.mp used.2⟩

theorem active_bucket_keys_distinct (rs : Ramps) {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (width offset : Nat) (keys : List Nat) (nd : keys.Nodup) :
    ((keys.flatMap fun k=>matchingRows (activeBucketPairs rs bs width offset k)).map Prod.fst).Nodup := by
  induction keys with
  | nil => simp
  | cons k keys ih =>
    have ku := List.nodup_cons.mp nd
    have pass := active_bucket_pairs_valid rs unique width offset k
    simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at pass
    rw [List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨pass.1,ih ku.2,?_⟩
    intro a ha b hb eq
    obtain ⟨d,dm,de⟩ := List.mem_map.mp ha
    obtain ⟨e,em,ee⟩ := List.mem_map.mp hb
    obtain ⟨other,om,hm⟩ := List.mem_flatMap.mp em
    have inD := active_bucket_pairs_included rs unique dm
    have inE := active_bucket_pairs_included rs unique hm
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map Prod.fst unique)).mp unique
    have same : d=e := inj d inD.1 e inE.1 (by omega)
    have keysEq : k=other := by rw [← inD.2,← inE.2,same]
    exact ku.1 (keysEq.symm ▸ om)

theorem active_bucket_plan_rows (rs : Ramps) (bs : Charges) (width offset : Nat) (median : Bool)
    (keys : List Nat) :
    matchingRows (roundClusterPairs (activeRoundClusters rs (keys.map (bucketRoundCluster bs width offset median))))=
      keys.flatMap fun k=>matchingRows (activeBucketPairs rs bs width offset k) := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    change matchingRows (activeBucketPairs rs bs width offset k++
      roundClusterPairs (activeRoundClusters rs (keys.map (bucketRoundCluster bs width offset median))))=
        matchingRows (activeBucketPairs rs bs width offset k)++
          keys.flatMap (fun q=>matchingRows (activeBucketPairs rs bs width offset q))
    have append : ∀ ps qs : List GapPair,matchingRows (ps++qs)=matchingRows ps++matchingRows qs := by
      intro ps qs
      simp [matchingRows,List.flatMap_append]
    rw [append,ih]

theorem active_bucket_plan_valid (rs : Ramps) {bs : Charges} (unique : (bs.map Prod.fst).Nodup)
    (width offset : Nat) (median : Bool) :
    gapMatchingValid bs (roundClusterPairs (activeRoundClusters rs (bucketRoundPlan bs width offset median)))=true := by
  let keys := occupiedBuckets bs width offset
  have nd : keys.Nodup := List.nodup_dedup _
  unfold gapMatchingValid
  rw [Bool.and_eq_true]
  have rows := active_bucket_plan_rows rs bs width offset median keys
  change matchingRows (roundClusterPairs (activeRoundClusters rs (bucketRoundPlan bs width offset median)))=
      keys.flatMap (fun k=>matchingRows (activeBucketPairs rs bs width offset k)) at rows
  rw [rows]
  refine ⟨decide_eq_true_eq.mpr (active_bucket_keys_distinct rs unique width offset keys nd),?_⟩
  apply List.all_eq_true.mpr
  intro d mem
  obtain ⟨key,_,hm⟩ := List.mem_flatMap.mp mem
  exact List.contains_iff_mem.mpr (active_bucket_pairs_included rs unique hm).1

theorem exact_bucket_plan_radius_zero {rs : Ramps} {bs : Charges}
    (fit : SampleFits rs bs) (unique : (bs.map Prod.fst).Nodup)
    (width offset : Nat) (median : Bool) :
    signedProfile rs (baseRadius (gridFine (clusterRoundRows bs
      (activeRoundClusters rs (bucketRoundPlan bs width offset median)))):Int)=0 := by
  let active := activeRoundClusters rs (bucketRoundPlan bs width offset median)
  have gate := active_bucket_plan_valid rs unique width offset median
  simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at gate
  rw [cluster_round_radius]
  exact matching_zero_gap_radius fit unique (roundClusterPairs active) gate.1 gate.2
    (active_round_cluster_zero rs _)

#print axioms active_bucket_pairs_valid
#print axioms active_bucket_keys_distinct
#print axioms active_bucket_plan_valid
#print axioms exact_bucket_plan_radius_zero

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
