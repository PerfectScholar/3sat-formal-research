import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSparseFiberMoment
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheckNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmCoarseFiberSamplesNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Is := encList I
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev T := encPair I Ds
private abbrev Ts := encList T
private abbrev R := encList (encPair N N)
private abbrev Samples := encOption Is
private abbrev Cell := encPair I Samples
private abbrev ST := encList Cell
private abbrev OB := encOption B
private abbrev K := encPair (encPair U Is) I
private abbrev L := encPair R Es
private abbrev M := encPair (encPair R Is) Es
private abbrev Q := encPair M V
private abbrev G := encPair M (encPair I Samples)

theorem sparse_pack_poly :
    ComputableInPolyTime (fun p : Int×JointPoint=>sparsePack p.1 p.2) (encPair I V) I :=
  intBin_add' (intBin_mul' (fst I V) (snd I V).fst') (snd I V).snd'

theorem sparse_radix_poly : ComputableInPolyTime sparseRadix N I :=
  intBin_natCast.comp (binary_add' (binary_mul' (const 2) id') (const 1))

theorem sparse_packed_rows_poly :
    ComputableInPolyTime (fun p : Int×GridRows=>sparsePackedRows p.1 p.2) (encPair I Es) Ds := by
  let env := fst (encPair I Es) E
  let row := snd (encPair I Es) E
  let packed := sparse_pack_poly.comp (env.fst'.prod row.snd')
  exact mapWithInput (f := fun (p : Int×GridRows) (d : Nat×JointPoint)=>
    (d.1,sparsePack p.1 d.2)) (snd I Es) (row.fst'.prod packed)

theorem sparse_cell_keys_poly :
    ComputableInPolyTime (fun p : Int×(Int×FiberSamples)=>sparseCellKeys p.1 p.2) (encPair I Cell) Is := by
  let P := encPair I Cell
  let env := fst P I
  let z := snd P I
  let data := snd I Cell
  let samples := (optionGetD Is).comp (data.snd'.prod (const []))
  let point := sparse_pack_poly.comp (env.fst'.prod (env.snd'.fst'.prod z))
  exact mapWithInput (f := fun (p : Int×(Int×FiberSamples)) z=>sparsePack p.1 (p.2.1,z)) samples point

theorem sparse_layer_keys_poly :
    ComputableInPolyTime (fun p : ((Nat×List Int)×Int)×List JointPoint=>
      sparseLayerKeys p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair K Vs) Is := by
  let env := fst K Vs
  let tab := fiber_sample_run_poly.comp (env.fst'.prod (snd K Vs))
  let row := snd (encPair K Vs) Cell
  let each := sparse_cell_keys_poly.comp ((fst (encPair K Vs) Cell).fst'.snd'.prod row)
  exact flatMapWithInput (f := fun (p : ((Nat×List Int)×Int)×List JointPoint) row=>
    sparseCellKeys p.1.2 row) tab each

private theorem sparse_carrier_suffixes (cap : Nat) (keys : List Int) (a : Int) (vs : List JointPoint) :
    sparseCarrierKeys cap keys a vs=
      (((CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails vs).map (fun p : JointPoint×List JointPoint=>p.1::p.2))++[[]]).flatMap
        (sparseLayerKeys cap keys a) := by
  induction vs with
  | nil => simp [sparseCarrierKeys,CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails]
  | cons v vs ih =>
    have eq : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (v::vs)=
        (v,vs)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails vs := by
      simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
        List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
      rfl
    rw [sparseCarrierKeys,eq,List.map_cons,List.cons_append,List.flatMap_cons,ih]

private theorem sparse_suffixes_poly :
    ComputableInPolyTime (fun vs : List JointPoint=>
      ((CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails vs).map (fun p=>p.1::p.2))++[[]]) Vs (encList Vs) := by
  let ix := encPair V U
  let f := fst Vs ix
  let i := snd Vs ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  have base : ComputableInPolyTime (fun vs : List JointPoint=>
      (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails vs).map (fun p=>p.1::p.2)) Vs (encList Vs) := by
    exact (mapWithInput (f := fun (vs : List JointPoint) (t : JointPoint×Nat)=>t.1::vs.drop (t.2+1))
      (zipIdx V) (cons' i.fst' drop)).of_enc_eq (fun vs=>by
        simp [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.map_map,Function.comp_def])
  exact listAppend' base (const [[]])

theorem sparse_carrier_keys_poly :
    ComputableInPolyTime (fun p : ((Nat×List Int)×Int)×List JointPoint=>
      sparseCarrierKeys p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair K Vs) Is := by
  let env := fst (encPair K Vs) Vs
  let sub := snd (encPair K Vs) Vs
  let each := sparse_layer_keys_poly.comp (env.fst'.prod sub)
  have run := flatMapWithInput (f := fun (p : ((Nat×List Int)×Int)×List JointPoint) vs=>
    sparseLayerKeys p.1.1.1 p.1.1.2 p.1.2 vs) (sparse_suffixes_poly.comp (snd K Vs)) each
  exact run.of_enc_eq (fun p=>by rw [sparse_carrier_suffixes]; rfl)

theorem sparse_error_terms_poly :
    ComputableInPolyTime (fun p : (Ramps×GridRows)×JointPoint=>sparseErrorTerms p.1.1 p.1.2 p.2.1 p.2.2)
      (encPair L V) Ts := by
  let env := fst L V
  let point := snd L V
  let actual := perturbed_rows_poly.comp env.snd'
  let terms := energy_condition_terms_poly.comp (sampled_patch_poly.comp (env.fst'.prod actual))
  let target := signed_profile_poly.comp (env.fst'.prod (intBin_add' point.fst' point.snd'))
  let bias := (intBin_neg.comp target).prod (const (encOut:=Ds) [])
  exact listAppend' terms (cons' bias (const []))

theorem sparse_moment_point_poly :
    ComputableInPolyTime (fun p : ((Ramps×List Int)×GridRows)×JointPoint=>
      sparseMomentPoint p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Q B := by
  let env := fst M V
  let rows := env.snd'
  let point := snd M V
  let a := sparse_radix_poly.comp (joint_radius_poly.comp (grid_fiber_vectors_poly.comp rows))
  let packed := sparse_packed_rows_poly.comp (a.prod rows)
  let key := sparse_pack_poly.comp (a.prod point)
  let terms := sparse_error_terms_poly.comp ((env.fst'.fst'.prod rows).prod point)
  let run := conditional_fiber_zero_poly.comp (((env.fst'.snd'.prod packed).prod key).prod terms)
  exact run.of_enc_eq (fun p=>rfl)

theorem sparse_moment_row_poly :
    ComputableInPolyTime (fun p : ((Ramps×List Int)×GridRows)×(Int×FiberSamples)=>
      sparseMomentRow p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) G OB := by
  let env := fst G I
  let z := snd G I
  let check := sparse_moment_point_poly.comp (env.fst'.prod (env.snd'.fst'.prod z))
  let source := snd M (encPair I Samples)
  have each : ComputableInPolyTime (fun p : (((Ramps×List Int)×GridRows)×(Int×FiberSamples))×List Int=>
      some (p.2.all (sparseMomentPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1))) (encPair G Is) OB := by
    let c := check.comp ((fst (encPair G Is) I).fst'.prod (snd (encPair G Is) I))
    exact (optionSome B).comp (allWithInput (test := fun (p : (((Ramps×List Int)×GridRows)×(Int×FiberSamples))×List Int) z=>
      sparseMomentPoint p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1 z) (snd G Is) c)
  exact (optionElimWithInput (body := fun (p : ((Ramps×List Int)×GridRows)×(Int×FiberSamples)) zs=>
    some (zs.all (sparseMomentPoint p.1.1.1 p.1.1.2 p.1.2 p.2.1))) source.snd' (const none) each).of_enc_eq
    (fun p=>by unfold sparseMomentRow; cases p.2.2 <;> rfl)

#print axioms sparse_carrier_keys_poly
#print axioms sparse_moment_point_poly
#print axioms sparse_moment_row_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

