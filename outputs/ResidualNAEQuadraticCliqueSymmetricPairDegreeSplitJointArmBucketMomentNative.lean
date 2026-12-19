import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheckNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketRoundNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev V := encPair D D
private abbrev Vs := encList V
private abbrev C := encPair N Vs
private abbrev Cs := encList C
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev A := encPair R Ds
private abbrev G := encPair A Cs
private abbrev F := encPair Ds RR
private abbrev H := encPair F B
private abbrev J := encPair (encPair A RR) B
private abbrev OB := encOption B
private abbrev Obs := encList OB

theorem cluster_moment_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×List RoundCluster=>clusterMomentCheck p.1.1 p.1.2 p.2) G OB := by
  let rs := (fst A Cs).fst'
  let bs := (fst A Cs).snd'
  let pairs := round_cluster_pairs_poly.comp cluster_round_active_poly
  let valid := gap_matching_valid_poly.comp (bs.prod pairs)
  let cap := coarse_head_cap_poly.comp (fst A Cs)
  let check := fine_moment_check_poly.comp ((rs.prod cap).prod cluster_round_grid_for_check_poly)
  exact (valid.ite check (const none)).of_enc_eq (fun p=>by simp [clusterMomentCheck])

theorem bucket_moment_candidate_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×(Nat×Nat))×Bool=>
      bucketMomentCandidate p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) J OB := by
  let frame := fst (encPair A RR) B
  let mode := snd (encPair A RR) B
  let plan := bucket_round_plan_poly.comp ((frame.fst'.snd'.prod frame.snd').prod mode)
  exact (cluster_moment_check_poly.comp (frame.fst'.prod plan)).of_enc_eq (fun p=>rfl)

theorem bucket_moment_offset_results_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Nat)×Nat=>
      [bucketMomentCandidate p.1.1.1 p.1.1.2 p.1.2 p.2 true,
       bucketMomentCandidate p.1.1.1 p.1.1.2 p.1.2 p.2 false])
      (encPair (encPair A N) N) Obs := by
  let frame := fst (encPair A N) N
  let offset := snd (encPair A N) N
  let req := frame.fst'.prod (frame.snd'.prod offset)
  let one := bucket_moment_candidate_poly.comp (req.prod (const true))
  let two := bucket_moment_candidate_poly.comp (req.prod (const false))
  exact cons' one (cons' two (const []))

theorem bucket_moment_width_results_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Nat=>
      (bucketRoundOffsets p.1.2 p.2).flatMap fun offset=>
        [bucketMomentCandidate p.1.1 p.1.2 p.2 offset true,
         bucketMomentCandidate p.1.1 p.1.2 p.2 offset false]) (encPair A N) Obs := by
  let offsets := bucket_round_offsets_poly.comp ((fst A N).snd'.prod (snd A N))
  let mapped := mapWithInput (f := fun (p : (Ramps×Charges)×Nat) offset=>
    [bucketMomentCandidate p.1.1 p.1.2 p.2 offset true,
     bucketMomentCandidate p.1.1 p.1.2 p.2 offset false]) offsets bucket_moment_offset_results_poly
  exact ((flatten OB).comp mapped).of_enc_eq (fun p=>by simp [List.flatMap_def])

theorem bucket_moment_ramp_results_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Ramp=>
      (bucketRoundOffsets p.1.2 p.2.1).flatMap fun offset=>
        [bucketMomentCandidate p.1.1 p.1.2 p.2.1 offset true,
         bucketMomentCandidate p.1.1 p.1.2 p.2.1 offset false]) (encPair A RR) Obs := by
  exact (bucket_moment_width_results_poly.comp ((fst A RR).prod (snd A RR).fst')).of_enc_eq (fun p=>rfl)

theorem bucket_moment_results_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>bucketMomentResults p.1 p.2) A Obs := by
  let mapped := mapWithInput (f := fun (p : Ramps×Charges) (r : Ramp)=>
    (bucketRoundOffsets p.2 r.1).flatMap fun offset=>
      [bucketMomentCandidate p.1 p.2 r.1 offset true,
       bucketMomentCandidate p.1 p.2 r.1 offset false]) (fst R Ds) bucket_moment_ramp_results_poly
  exact ((flatten OB).comp mapped).of_enc_eq (fun p=>by simp [bucketMomentResults,List.flatMap_def])

theorem bucket_moment_sample_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>bucketMomentSample p.1 p.2) A OB := by
  let run := first_head_decision_poly.comp bucket_moment_results_poly
  have body : ComputableInPolyTime (fun p : (Ramps×Charges)×Bool=>some p.2) (encPair A B) OB :=
    (optionSome B).comp (snd A B)
  exact (optionElimWithInput (body := fun (_ : Ramps×Charges) b=>some b)
    run bucket_round_sample_poly body).of_enc_eq (fun p=>by
      unfold bucketMomentSample
      change OB (match firstHeadDecision (bucketMomentResults p.1 p.2) with
        | some b => some b
        | none => bucketRoundSample p.1 p.2) =
        OB ((firstHeadDecision (bucketMomentResults p.1 p.2)).elim (bucketRoundSample p.1 p.2) (fun b=>some b))
      cases firstHeadDecision (bucketMomentResults p.1 p.2) <;> rfl)

#print axioms cluster_moment_check_poly
#print axioms bucket_moment_results_poly
#print axioms bucket_moment_sample_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
