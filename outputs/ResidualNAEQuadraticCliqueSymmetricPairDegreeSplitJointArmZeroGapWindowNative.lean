import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroGapWindow
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmZeroCoreGateNative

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
private abbrev Ns := encList N
private abbrev V := encPair D D
private abbrev Vs := encList V
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev A := encPair R Ds
private abbrev F := encPair R Vs
private abbrev G := encPair A Vs

theorem pair_gap_poly : ComputableInPolyTime pairGap V N := by
  let x := intBin_natCast.comp (intBin_natAbs.comp (fst D D).snd')
  let y := intBin_natCast.comp (intBin_natAbs.comp (snd D D).snd')
  exact intBin_natAbs.comp (intBin_sub' x y)

theorem matching_gap_radius_poly : ComputableInPolyTime matchingGapRadius Vs N :=
  binary_sum.comp (map pair_gap_poly)

theorem matching_rows_poly : ComputableInPolyTime matchingRows Vs Ds := by
  let each : ComputableInPolyTime (fun p : GapPair=>[p.1,p.2]) V Ds :=
    cons' (fst D D) (cons' (snd D D) (const []))
  exact ((flatten D).comp (map each)).of_enc_eq (fun p=>by simp [matchingRows,List.flatMap_def])

theorem zero_gap_pairs_poly :
    ComputableInPolyTime (fun p : Ramps×List GapPair=>zeroGapPairs p.1 p.2) F Vs := by
  let rs := (fst F V).fst'
  let gap := intBin_natCast.comp (pair_gap_poly.comp (snd F V))
  let value := signed_profile_poly.comp (rs.prod gap)
  exact filterWithInput (test := fun (p : Ramps×List GapPair) q=>signedProfile p.1 (pairGap q:Int)==0)
    (snd R Vs) (beq value (const 0))

private theorem gap_names_nodup_poly :
    ComputableInPolyTime (fun xs : List Nat=>decide xs.Nodup) Ns B := by
  let len := length_list N
  apply (beq (len.comp (CanonicalResidual.AutarkyProfile.dedup_poly N)) len).of_enc_eq
  intro xs
  apply congrArg B
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,beq_iff_eq]
  exact ⟨fun h=>congrArg List.length (List.dedup_eq_self.mpr h),
    fun eq=>((List.dedup_sublist xs).eq_of_length eq) ▸ List.nodup_dedup xs⟩

theorem gap_matching_valid_poly :
    ComputableInPolyTime (fun p : Charges×List GapPair=>gapMatchingValid p.1 p.2)
      (encPair Ds Vs) B := by
  let rows := matching_rows_poly.comp (snd Ds Vs)
  let distinct := gap_names_nodup_poly.comp ((map (fst N I)).comp rows)
  let frame := fst (encPair Ds Vs) D
  let target := snd (encPair Ds Vs) D
  let inside := frame.fst'
  let each := contains inside target
  let included := allWithInput (test := fun (p : Charges×List GapPair) d=>p.1.contains d) rows each
  exact bool_and' distinct included

theorem gap_matching_gate_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×List GapPair=>gapMatchingGate p.1.1 p.1.2 p.2) G B := by
  let frame := fst A Vs
  let active := zero_gap_pairs_poly.comp (frame.fst'.prod (snd A Vs))
  let valid := gap_matching_valid_poly.comp (frame.snd'.prod active)
  let total := intBin_natCast.comp (matching_gap_radius_poly.comp active)
  let value := signed_profile_poly.comp (frame.fst'.prod total)
  exact (valid.ite (beq value (const 0)) (const true)).of_enc_eq (fun p=>by simp [gapMatchingGate])

theorem gap_window_poly :
    ComputableInPolyTime (fun p : Charges×(Nat×Nat)=>gapWindow p.1 p.2.1 p.2.2)
      (encPair Ds RR) Ds := by
  let frame := fst (encPair Ds RR) D
  let d := snd (encPair Ds RR) D
  let a := frame.snd'.fst'
  let hi := binary_add' a frame.snd'.snd'
  let val := intBin_natAbs.comp d.snd'
  exact filterWithInput (test := fun (p : Charges×(Nat×Nat)) d=>decide (p.2.1≤d.2.natAbs ∧ d.2.natAbs≤p.2.1+p.2.2))
    (fst Ds RR) ((bool_and' (binary_le' a val) (binary_le' val hi)).of_enc_eq (fun p=>by simp))

theorem gap_magnitude_sort_poly :
    ComputableInPolyTime (fun bs : Charges=>bs.insertionSort (fun x y : Nat×Int=>x.2.natAbs≤y.2.natAbs)) Ds Ds := by
  let x := (fst (encPair Ds D) D).snd'
  let y := snd (encPair Ds D) D
  exact insertionSortWithInput (r := fun (_ : Charges) a b=>a.2.natAbs≤b.2.natAbs) id'
    (binary_le' (intBin_natAbs.comp x.snd') (intBin_natAbs.comp y.snd'))

theorem mirror_gap_matching_poly : ComputableInPolyTime mirrorGapMatching Ds Vs := by
  have reverse : ComputableInPolyTime (List.reverse : Charges→Charges) Ds Ds := listReverseWithInput id'
  let sorted := gap_magnitude_sort_poly
  let paired := (zip D D).comp (sorted.prod (reverse.comp sorted))
  let x := snd Ds V
  exact filterWithInput (test := fun (_ : Charges) (p : GapPair)=>decide (p.1.1<p.2.1))
    paired (binary_lt' x.fst'.fst' x.snd'.fst')

theorem gap_window_test_poly :
    ComputableInPolyTime (fun p : ((Ramps×Charges)×Ramp)×(Nat×Int)=>
      gapMatchingGate p.1.1.1 p.1.1.2 (mirrorGapMatching (gapWindow p.1.1.2 p.2.2.natAbs p.1.2.1)))
      (encPair (encPair A RR) D) B := by
  let ctx := fst (encPair A RR) D
  let d := snd (encPair A RR) D
  let bs := ctx.fst'.snd'
  let w := gap_window_poly.comp (bs.prod ((intBin_natAbs.comp d.snd').prod ctx.snd'.fst'))
  let matching := mirror_gap_matching_poly.comp w
  exact gap_matching_gate_poly.comp (ctx.fst'.prod matching)

theorem gap_window_inner_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×Ramp=>
      p.1.2.all fun d=>gapMatchingGate p.1.1 p.1.2 (mirrorGapMatching (gapWindow p.1.2 d.2.natAbs p.2.1)))
      (encPair A RR) B := by
  exact allWithInput (test := fun (p : (Ramps×Charges)×Ramp) (d : Nat×Int)=>
    gapMatchingGate p.1.1 p.1.2 (mirrorGapMatching (gapWindow p.1.2 d.2.natAbs p.2.1)))
    (fst A RR).snd' gap_window_test_poly

theorem gap_window_gate_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>gapWindowGate p.1 p.2) A B := by
  exact allWithInput (test := fun (p : Ramps×Charges) (r : Ramp)=>
    p.2.all (fun d=>gapMatchingGate p.1 p.2 (mirrorGapMatching (gapWindow p.2 d.2.natAbs r.1))))
    (fst R Ds) gap_window_inner_poly
#print axioms gap_matching_gate_poly
#print axioms mirror_gap_matching_poly
#print axioms gap_window_gate_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
