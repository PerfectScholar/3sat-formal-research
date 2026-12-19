import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmClusterRound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapWindowNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev V := encPair D D
private abbrev Vs := encList V
private abbrev E := encPair N (encPair I I)
private abbrev Es := encList E
private abbrev C := encPair N Vs
private abbrev Cs := encList C
private abbrev R := encList (encPair N N)
private abbrev A := encPair R Ds
private abbrev G := encPair A Cs
private abbrev OB := encOption B

theorem aligned_unit_poly : ComputableInPolyTime alignedUnit I I := by
  exact ((intBin_le' (const 0) (id' (encIn:=I))).ite (const (encOut:=I) 1) (const (encOut:=I) (-1))).of_enc_eq
    (fun p=>by simp [alignedUnit])

theorem round_magnitude_row_poly :
    ComputableInPolyTime (fun p : Nat×(Nat×Int)=>roundMagnitudeRow p.1 p.2) (encPair N D) E := by
  let d := snd N D
  let center := intBin_natCast.comp (fst N D)
  let anchor := intBin_mul' (aligned_unit_poly.comp d.snd') center
  exact d.fst'.prod (anchor.prod (intBin_sub' d.snd' anchor))

theorem pair_clamp_poly :
    ComputableInPolyTime (fun p : Nat×GapPair=>pairClamp p.1 p.2) (encPair N V) N := by
  let pair := snd N V
  let a := intBin_natAbs.comp pair.fst'.snd'
  let b := intBin_natAbs.comp pair.snd'.snd'
  exact binary_min' (binary_max' (fst N V) (binary_min' a b)) (binary_max' a b)

theorem pair_rounded_grid_poly :
    ComputableInPolyTime (fun p : Nat×GapPair=>pairRoundedGrid p.1 p.2) (encPair N V) Es := by
  let pair := snd N V
  let c := pair_clamp_poly
  let a := round_magnitude_row_poly.comp (c.prod pair.fst')
  let b := round_magnitude_row_poly.comp (c.prod pair.snd')
  exact cons' a (cons' b (const []))

theorem matching_rounded_grid_poly :
    ComputableInPolyTime (fun p : RoundCluster=>matchingRoundedGrid p.1 p.2) C Es := by
  let each := pair_rounded_grid_poly.comp ((fst C V).fst'.prod (snd C V))
  let mapped := mapWithInput (f := fun (p : RoundCluster) q=>pairRoundedGrid p.1 q) (snd N Vs) each
  exact ((flatten E).comp mapped).of_enc_eq (fun p=>by simp [matchingRoundedGrid,List.flatMap_def])

theorem unpaired_rows_poly :
    ComputableInPolyTime (fun p : Charges×List GapPair=>unpairedRows p.1 p.2) (encPair Ds Vs) Ds := by
  let frame := fst (encPair Ds Vs) D
  let picked := matching_rows_poly.comp frame.snd'
  let test := bool_not.comp (contains picked (snd (encPair Ds Vs) D))
  exact filterWithInput (test := fun (p : Charges×List GapPair) d=>!(matchingRows p.2).contains d)
    (fst Ds Vs) test

theorem unchanged_grid_poly : ComputableInPolyTime unchangedGrid Ds Es := by
  exact map ((fst N I).prod ((snd N I).prod (const 0)))

theorem round_cluster_pairs_poly : ComputableInPolyTime roundClusterPairs Cs Vs :=
  ((flatten V).comp (map (snd N Vs))).of_enc_eq (fun p=>by simp [roundClusterPairs,List.flatMap_def])

theorem round_cluster_grid_poly : ComputableInPolyTime roundClusterGrid Cs Es :=
  ((flatten E).comp (map matching_rounded_grid_poly)).of_enc_eq (fun p=>by simp [roundClusterGrid,List.flatMap_def])

theorem cluster_round_rows_poly :
    ComputableInPolyTime (fun p : Charges×List RoundCluster=>clusterRoundRows p.1 p.2)
      (encPair Ds Cs) Es := by
  let cs := snd Ds Cs
  let grid := round_cluster_grid_poly.comp cs
  let pairs := round_cluster_pairs_poly.comp cs
  let rest := unpaired_rows_poly.comp ((fst Ds Cs).prod pairs)
  exact listAppend' grid (unchanged_grid_poly.comp rest)

theorem active_round_clusters_poly :
    ComputableInPolyTime (fun p : Ramps×List RoundCluster=>activeRoundClusters p.1 p.2) (encPair R Cs) Cs := by
  let frame := fst (encPair R Cs) C
  let c := snd (encPair R Cs) C
  let active := zero_gap_pairs_poly.comp (frame.fst'.prod c.snd')
  exact mapWithInput (f := fun (p : Ramps×List RoundCluster) c=>(c.1,zeroGapPairs p.1 c.2))
    (snd R Cs) (c.fst'.prod active)

theorem cluster_round_active_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×List RoundCluster=>activeRoundClusters p.1.1 p.2) G Cs :=
  active_round_clusters_poly.comp ((fst A Cs).fst'.prod (snd A Cs))

theorem cluster_round_grid_for_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×List RoundCluster=>
      clusterRoundRows p.1.2 (activeRoundClusters p.1.1 p.2)) G Es :=
  cluster_round_rows_poly.comp ((fst A Cs).snd'.prod cluster_round_active_poly)

theorem cluster_round_check_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×List RoundCluster=>clusterRoundCheck p.1.1 p.1.2 p.2) G OB := by
  let rs := (fst A Cs).fst'
  let bs := (fst A Cs).snd'
  let pairs := round_cluster_pairs_poly.comp cluster_round_active_poly
  let valid := gap_matching_valid_poly.comp (bs.prod pairs)
  let radius := base_radius_poly.comp (grid_fine_poly.comp cluster_round_grid_for_check_poly)
  let value := signed_profile_poly.comp (rs.prod (intBin_natCast.comp radius))
  let go := perturb_sample_check_poly.comp (rs.prod cluster_round_grid_for_check_poly)
  exact (valid.ite ((beq value (const 0)).ite ((beq radius (const 0)).ite (const none) go)
    (const (encOut:=OB) (some false))) (const none)).of_enc_eq
    (fun p=>by simp [clusterRoundCheck])

#print axioms matching_rounded_grid_poly
#print axioms cluster_round_rows_poly
#print axioms cluster_round_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
