import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmClusterRound

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

def magnitudeBucket (width offset : Nat) (d : Nat×Int) : Nat :=
  (d.2.natAbs+offset)/(max width 1)

def occupiedBuckets (bs : Charges) (width offset : Nat) : List Nat :=
  (bs.map (magnitudeBucket width offset)).dedup

def bucketRows (bs : Charges) (width offset key : Nat) : Charges :=
  bs.filter fun d=>magnitudeBucket width offset d==key

def bucketCenter (median : Bool) (bs : Charges) : Nat :=
  let ordered := bs.insertionSort (fun x y : Nat×Int=>x.2.natAbs≤y.2.natAbs)
  let i := if median then ordered.length/2 else 0
  (ordered[i]?.getD (0,0)).2.natAbs

def bucketRoundCluster (bs : Charges) (width offset : Nat) (median : Bool) (key : Nat) : RoundCluster :=
  let rows := bucketRows bs width offset key
  (bucketCenter median rows,mirrorGapMatching rows)

def bucketRoundPlan (bs : Charges) (width offset : Nat) (median : Bool) : List RoundCluster :=
  (occupiedBuckets bs width offset).map (bucketRoundCluster bs width offset median)

def bucketRoundOffsets (bs : Charges) (width : Nat) : List Nat :=
  0::bs.map (fun d=>max width 1-d.2.natAbs%(max width 1))

def bucketRoundCandidate (rs : Ramps) (bs : Charges) (width offset : Nat) (median : Bool) : Option Bool :=
  clusterRoundCheck rs bs (bucketRoundPlan bs width offset median)

def bucketRoundResults (rs : Ramps) (bs : Charges) : List (Option Bool) :=
  rs.flatMap fun r=>(bucketRoundOffsets bs r.1).flatMap fun offset=>
    [bucketRoundCandidate rs bs r.1 offset true,bucketRoundCandidate rs bs r.1 offset false]

def bucketRoundSample (rs : Ramps) (bs : Charges) : Option Bool :=
  match firstHeadDecision (bucketRoundResults rs bs) with
  | some b=>some b
  | none=>gapPrecheckedSample rs bs

theorem bucket_round_result_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (mem : some o∈bucketRoundResults rs bs) :
    o=true↔SampleFits rs bs := by
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨offset,_,hm⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with eq | eq
  · exact cluster_round_check_exact unique eq.symm
  · exact cluster_round_check_exact unique eq.symm

theorem bucket_round_sample_exact {rs : Ramps} {bs : Charges} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : bucketRoundSample rs bs=some o) :
    o=true↔SampleFits rs bs := by
  cases h : firstHeadDecision (bucketRoundResults rs bs) with
  | none =>
    exact gap_prechecked_sample_exact unique (by simpa [bucketRoundSample,h] using hit)
  | some b =>
    have eq : b=o := by simpa [bucketRoundSample,h] using hit
    rw [← eq]
    exact bucket_round_result_exact unique (first_head_decision_mem h)

theorem bucket_round_sample_preserves {rs : Ramps} {bs : Charges}
    (unique : (bs.map Prod.fst).Nodup) (hit : gapPrecheckedSample rs bs=some true) :
    bucketRoundSample rs bs=some true := by
  cases h : firstHeadDecision (bucketRoundResults rs bs) with
  | none => simp [bucketRoundSample,h,hit]
  | some b =>
    have fit := (gap_prechecked_sample_exact unique hit).mp rfl
    have eq := (bucket_round_result_exact unique (first_head_decision_mem h)).mpr fit
    simp [bucketRoundSample,h,eq]

theorem bucket_round_magnitude_control :
    (gridCoarse (clusterRoundRows [(0,17),(1,18),(2,20)]
      (activeRoundClusters (centeredRamps 8 3) (bucketRoundPlan [(0,17),(1,18),(2,20)] 8 0 true)))).map
        (fun d=>d.2.natAbs)=[18,18,18] := by decide

theorem bucket_round_decision_control :
    bucketRoundCandidate (centeredRamps 8 2) [(0,17),(1,18)] 8 0 true=some true := by decide

#print axioms bucket_round_sample_exact
#print axioms bucket_round_sample_preserves
#print axioms bucket_round_magnitude_control
#print axioms bucket_round_decision_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
