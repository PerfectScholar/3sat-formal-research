import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmBucketRound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmClusterRoundNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Ns := encList N
private abbrev V := encPair D D
private abbrev Vs := encList V
private abbrev C := encPair N Vs
private abbrev Cs := encList C
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev A := encPair R Ds
private abbrev F := encPair Ds RR
private abbrev H := encPair F B
private abbrev J := encPair (encPair A RR) B
private abbrev OB := encOption B
private abbrev Obs := encList OB

theorem magnitude_bucket_poly :
    ComputableInPolyTime (fun p : (Nat×Nat)×(Nat×Int)=>magnitudeBucket p.1.1 p.1.2 p.2)
      (encPair RR D) N := by
  let w := fst RR D
  let d := snd RR D
  exact binary_div' (binary_add' (intBin_natAbs.comp d.snd') w.snd') (binary_max' w.fst' (const 1))

theorem occupied_buckets_poly :
    ComputableInPolyTime (fun p : Charges×(Nat×Nat)=>occupiedBuckets p.1 p.2.1 p.2.2) F Ns := by
  let each := magnitude_bucket_poly.comp ((fst F D).snd'.prod (snd F D))
  let keys := mapWithInput (f := fun (p : Charges×(Nat×Nat)) d=>magnitudeBucket p.2.1 p.2.2 d)
    (fst Ds RR) each
  exact (CanonicalResidual.AutarkyProfile.dedup_poly N).comp keys

theorem bucket_rows_poly :
    ComputableInPolyTime (fun p : (Charges×(Nat×Nat))×Nat=>bucketRows p.1.1 p.1.2.1 p.1.2.2 p.2)
      (encPair F N) Ds := by
  let frame := fst (encPair F N) D
  let d := snd (encPair F N) D
  let v := magnitude_bucket_poly.comp (frame.fst'.snd'.prod d)
  exact filterWithInput (test := fun (p : (Charges×(Nat×Nat))×Nat) d=>magnitudeBucket p.1.2.1 p.1.2.2 d==p.2)
    (fst F N).fst' (beq v frame.snd')

theorem bucket_center_poly :
    ComputableInPolyTime (fun p : Bool×Charges=>bucketCenter p.1 p.2) (encPair B Ds) N := by
  let sorted := gap_magnitude_sort_poly.comp (snd B Ds)
  let middle := unary_div' ((length_list D).comp sorted) (const 2)
  let i := (fst B Ds).ite middle (const (encOut:=U) 0)
  exact intBin_natAbs.comp (listGetDWithInput sorted i (0,0)).snd'

theorem bucket_round_cluster_poly :
    ComputableInPolyTime (fun p : ((Charges×(Nat×Nat))×Bool)×Nat=>
      bucketRoundCluster p.1.1.1 p.1.1.2.1 p.1.1.2.2 p.1.2 p.2)
      (encPair H N) C := by
  let frame := fst H N
  let key := snd H N
  let rows := bucket_rows_poly.comp (frame.fst'.prod key)
  let center := bucket_center_poly.comp (frame.snd'.prod rows)
  exact center.prod (mirror_gap_matching_poly.comp rows)

theorem bucket_round_plan_poly :
    ComputableInPolyTime (fun p : (Charges×(Nat×Nat))×Bool=>bucketRoundPlan p.1.1 p.1.2.1 p.1.2.2 p.2) H Cs := by
  let keys := occupied_buckets_poly.comp (fst F B)
  exact mapWithInput (f := fun (p : (Charges×(Nat×Nat))×Bool) key=>
    bucketRoundCluster p.1.1 p.1.2.1 p.1.2.2 p.2 key) keys bucket_round_cluster_poly

theorem bucket_round_offsets_poly :
    ComputableInPolyTime (fun p : Charges×Nat=>bucketRoundOffsets p.1 p.2) (encPair Ds N) Ns := by
  let frame := fst (encPair Ds N) D
  let d := snd (encPair Ds N) D
  let width := binary_max' frame.snd' (const 1)
  let each := binary_sub' width (binary_mod' (intBin_natAbs.comp d.snd') width)
  let mapped := mapWithInput (f := fun (p : Charges×Nat) d=>max p.2 1-d.2.natAbs%(max p.2 1))
    (fst Ds N) each
  exact cons' (const 0) mapped

theorem bucket_round_candidate_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×(Nat×Nat))×Bool=>
      bucketRoundCandidate p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2) J OB := by
  let frame := fst (encPair A RR) B
  let mode := snd (encPair A RR) B
  let plan := bucket_round_plan_poly.comp ((frame.fst'.snd'.prod frame.snd').prod mode)
  exact (cluster_round_check_poly.comp (frame.fst'.prod plan)).of_enc_eq (fun p=>rfl)

theorem bucket_round_offset_results_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Nat)×Nat=>
      [bucketRoundCandidate p.1.1.1 p.1.1.2 p.1.2 p.2 true,
       bucketRoundCandidate p.1.1.1 p.1.1.2 p.1.2 p.2 false])
      (encPair (encPair A N) N) Obs := by
  let frame := fst (encPair A N) N
  let offset := snd (encPair A N) N
  let req := frame.fst'.prod (frame.snd'.prod offset)
  let one := bucket_round_candidate_poly.comp (req.prod (const true))
  let two := bucket_round_candidate_poly.comp (req.prod (const false))
  exact cons' one (cons' two (const []))

theorem bucket_round_width_results_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Nat=>
      (bucketRoundOffsets p.1.2 p.2).flatMap fun offset=>
        [bucketRoundCandidate p.1.1 p.1.2 p.2 offset true,
         bucketRoundCandidate p.1.1 p.1.2 p.2 offset false]) (encPair A N) Obs := by
  let offsets := bucket_round_offsets_poly.comp ((fst A N).snd'.prod (snd A N))
  let mapped := mapWithInput (f := fun (p : (Ramps×Charges)×Nat) offset=>
    [bucketRoundCandidate p.1.1 p.1.2 p.2 offset true,
     bucketRoundCandidate p.1.1 p.1.2 p.2 offset false]) offsets bucket_round_offset_results_poly
  exact ((flatten OB).comp mapped).of_enc_eq (fun p=>by simp [List.flatMap_def])

theorem bucket_round_ramp_results_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Ramp=>
      (bucketRoundOffsets p.1.2 p.2.1).flatMap fun offset=>
        [bucketRoundCandidate p.1.1 p.1.2 p.2.1 offset true,
         bucketRoundCandidate p.1.1 p.1.2 p.2.1 offset false]) (encPair A RR) Obs := by
  exact (bucket_round_width_results_poly.comp ((fst A RR).prod (snd A RR).fst')).of_enc_eq (fun p=>rfl)

theorem bucket_round_results_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>bucketRoundResults p.1 p.2) A Obs := by
  let mapped := mapWithInput (f := fun (p : Ramps×Charges) (r : Ramp)=>
    (bucketRoundOffsets p.2 r.1).flatMap fun offset=>
      [bucketRoundCandidate p.1 p.2 r.1 offset true,
       bucketRoundCandidate p.1 p.2 r.1 offset false]) (fst R Ds) bucket_round_ramp_results_poly
  exact ((flatten OB).comp mapped).of_enc_eq (fun p=>by simp [bucketRoundResults,List.flatMap_def])

theorem bucket_round_sample_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>bucketRoundSample p.1 p.2) A OB := by
  let run := first_head_decision_poly.comp bucket_round_results_poly
  have body : ComputableInPolyTime (fun p : (Ramps×Charges)×Bool=>some p.2) (encPair A B) OB :=
    (optionSome B).comp (snd A B)
  exact (optionElimWithInput (body := fun (_ : Ramps×Charges) b=>some b)
    run gap_prechecked_sample_poly body).of_enc_eq (fun p=>by
      unfold bucketRoundSample
      change OB (match firstHeadDecision (bucketRoundResults p.1 p.2) with
        | some b => some b
        | none => gapPrecheckedSample p.1 p.2) =
        OB ((firstHeadDecision (bucketRoundResults p.1 p.2)).elim (gapPrecheckedSample p.1 p.2) (fun b=>some b))
      cases firstHeadDecision (bucketRoundResults p.1 p.2) <;> rfl)

#print axioms bucket_round_plan_poly
#print axioms bucket_round_results_poly
#print axioms bucket_round_sample_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
