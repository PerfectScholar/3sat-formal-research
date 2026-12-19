import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmMatchingRound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmPerturbationCheck

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective
set_option maxHeartbeats 3500000

abbrev RoundCluster := Nat×List GapPair

def roundClusterPairs (cs : List RoundCluster) : List GapPair := cs.flatMap Prod.snd

def roundClusterGrid (cs : List RoundCluster) : GridRows :=
  cs.flatMap fun c=>matchingRoundedGrid c.1 c.2

theorem round_cluster_grid_actual (cs : List RoundCluster) :
    perturbedRows (roundClusterGrid cs)=matchingRows (roundClusterPairs cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change perturbedRows (matchingRoundedGrid c.1 c.2++roundClusterGrid cs)=
      matchingRows (c.2++roundClusterPairs cs)
    have left : perturbedRows (matchingRoundedGrid c.1 c.2++roundClusterGrid cs)=
        perturbedRows (matchingRoundedGrid c.1 c.2)++perturbedRows (roundClusterGrid cs) := by simp [perturbedRows]
    rw [left,matching_rounded_actual,ih]
    simp [matchingRows,List.flatMap_append]

theorem round_cluster_grid_radius (cs : List RoundCluster) :
    baseRadius (gridFine (roundClusterGrid cs))=matchingGapRadius (roundClusterPairs cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change baseRadius (gridFine (matchingRoundedGrid c.1 c.2++roundClusterGrid cs))=
      matchingGapRadius (c.2++roundClusterPairs cs)
    have left : baseRadius (gridFine (matchingRoundedGrid c.1 c.2++roundClusterGrid cs))=
        baseRadius (gridFine (matchingRoundedGrid c.1 c.2))+baseRadius (gridFine (roundClusterGrid cs)) := by
      simp [gridFine,baseRadius,List.map_append,List.sum_append]
    rw [left,matching_rounded_radius,ih]
    simp [matchingGapRadius,List.sum_append]

def clusterRoundRows (bs : Charges) (cs : List RoundCluster) : GridRows :=
  roundClusterGrid cs++unchangedGrid (unpairedRows bs (roundClusterPairs cs))

theorem cluster_round_actual (bs : Charges) (cs : List RoundCluster) :
    perturbedRows (clusterRoundRows bs cs)=matchingRows (roundClusterPairs cs)++
      unpairedRows bs (roundClusterPairs cs) := by
  unfold clusterRoundRows perturbedRows
  rw [List.map_append]
  exact congrArg₂ List.append (round_cluster_grid_actual cs) (unchanged_grid_actual _)

theorem cluster_round_radius (bs : Charges) (cs : List RoundCluster) :
    baseRadius (gridFine (clusterRoundRows bs cs))=matchingGapRadius (roundClusterPairs cs) := by
  have eq : baseRadius (gridFine (clusterRoundRows bs cs))=
      baseRadius (gridFine (roundClusterGrid cs))+
        baseRadius (gridFine (unchangedGrid (unpairedRows bs (roundClusterPairs cs)))) := by
    simp [clusterRoundRows,gridFine,baseRadius,List.map_append,List.sum_append]
  rw [eq,round_cluster_grid_radius,unchanged_grid_radius,add_zero]

theorem cluster_round_perm {bs : Charges} {cs : List RoundCluster}
    (unique : (bs.map Prod.fst).Nodup) (valid : gapMatchingValid bs (roundClusterPairs cs)=true) :
    (perturbedRows (clusterRoundRows bs cs)).Perm bs := by
  have old := matching_round_perm 0 unique valid
  rw [matching_round_actual] at old
  rwa [cluster_round_actual]

theorem cluster_round_labels {bs : Charges} {cs : List RoundCluster}
    (unique : (bs.map Prod.fst).Nodup) (valid : gapMatchingValid bs (roundClusterPairs cs)=true) :
    ((clusterRoundRows bs cs).map Prod.fst).Nodup := by
  have perm := (cluster_round_perm unique valid).map Prod.fst
  rw [(perturb_labels (clusterRoundRows bs cs)).2.2] at perm
  exact perm.nodup_iff.mpr unique

def activeRoundClusters (rs : Ramps) (cs : List RoundCluster) : List RoundCluster :=
  cs.map fun c=>(c.1,zeroGapPairs rs c.2)

theorem active_round_cluster_zero (rs : Ramps) (cs : List RoundCluster) :
    ∀ p∈roundClusterPairs (activeRoundClusters rs cs),signedProfile rs (pairGap p:Int)=0 := by
  intro p mem
  obtain ⟨c,cm,pm⟩ := List.mem_flatMap.mp mem
  obtain ⟨raw,_,rfl⟩ := List.mem_map.mp cm
  exact beq_iff_eq.mp (List.mem_filter.mp pm).2

def clusterRoundCheck (rs : Ramps) (bs : Charges) (cs : List RoundCluster) : Option Bool :=
  let active := activeRoundClusters rs cs
  let rows := clusterRoundRows bs active
  let radius := baseRadius (gridFine rows)
  if gapMatchingValid bs (roundClusterPairs active) then
    if signedProfile rs (radius:Int)=0 then
      if radius=0 then none else perturbSampleCheck rs rows
    else some false
  else none

theorem cluster_round_check_exact {rs : Ramps} {bs : Charges} {cs : List RoundCluster} {o : Bool}
    (unique : (bs.map Prod.fst).Nodup) (hit : clusterRoundCheck rs bs cs=some o) :
    o=true↔SampleFits rs bs := by
  let active := activeRoundClusters rs cs
  let rows := clusterRoundRows bs active
  let radius := baseRadius (gridFine rows)
  by_cases passed : gapMatchingValid bs (roundClusterPairs active)=true
  · have perm := sample_fit_perm (rs:=rs) (cluster_round_perm unique passed)
    have nd := cluster_round_labels unique passed
    by_cases zero : signedProfile rs (radius:Int)=0
    · by_cases empty : radius=0
      · simp [clusterRoundCheck,active,rows,radius,passed,empty,signedProfile,profile_zero] at hit
      · have result : perturbSampleCheck rs rows=some o := by
          simpa [clusterRoundCheck,active,rows,radius,passed,zero,empty] using hit
        exact (perturb_sample_check_exact nd result).trans perm
    · have eq : false=o := by simpa [clusterRoundCheck,active,rows,radius,passed,zero] using hit
      rw [← eq]
      constructor
      · intro h
        contradiction
      · intro fit
        exfalso
        apply zero
        have hs := passed
        simp only [gapMatchingValid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.contains_iff_mem] at hs
        rw [show radius=matchingGapRadius (roundClusterPairs active) from cluster_round_radius bs active]
        exact matching_zero_gap_radius fit unique _ hs.1 hs.2 (active_round_cluster_zero rs cs)
  · simp [clusterRoundCheck,active,passed] at hit

#print axioms round_cluster_grid_radius
#print axioms cluster_round_perm
#print axioms cluster_round_check_exact

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
