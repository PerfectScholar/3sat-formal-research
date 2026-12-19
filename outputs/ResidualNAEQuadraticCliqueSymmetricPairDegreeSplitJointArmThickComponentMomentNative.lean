import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCheck
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountBoundNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmFineFiberMomentCheckNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Id := encPair I V
private abbrev Ids := encList Id
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev T := encPair I Ds
private abbrev Ts := encList T
private abbrev R := encList (encPair N N)
private abbrev Is := encList I
private abbrev Tab := encList (encPair I Vs)
private abbrev CT := encList (encPair Id N)
private abbrev Layer := encPair E (encOption (encPair Tab Ids))
private abbrev Layers := encList Layer
private abbrev MD := encPair (encPair N CT) Layers
private abbrev Geo := encPair (encPair R N) Is
private abbrev A := encPair Geo Es
private abbrev Count := encPair (encPair MD Ds) Id
private abbrev S := encPair (encPair MD Id) Ts
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev P := encPair (encPair (encPair R N) Es) MD
private abbrev M := encPair P Id

theorem thick_moment_data_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×List Int)×GridRows=>
      thickMomentData p.1.1.1 p.1.1.2 p.1.2 p.2) A MD := by
  let env := fst Geo Es
  let radius := env.fst'.snd'
  let keys := env.snd'
  let lim := binary_pow' (const 3) ((length_list E).comp (snd Geo Es))
  let base := unit_fiber_start_radius_poly.comp (keys.prod radius)
  let start := thick_count_start_poly.comp (base.prod radius)
  exact (lim.prod start).prod thick_prepare_layers_poly

theorem thick_data_ready_poly : ComputableInPolyTime thickDataReady MD B :=
  allWithInput (test := fun (_ : ThickMomentData) (stage : ThickPreparedLayer)=>stage.2.isSome)
    (snd (encPair N CT) Layers) (optionIsSome (snd MD Layer).snd')

theorem thick_routed_count_poly :
    ComputableInPolyTime (fun p : (ThickMomentData×SpinConditions)×ThickComponentId=>
      thickRoutedCount p.1.1 p.1.2 p.2) Count N := by
  let env := fst (encPair MD Ds) Id
  let data := env.fst'
  let cs := env.snd'
  let k := snd (encPair MD Ds) Id
  let ctx := (cs.prod data.fst'.fst').prod data.fst'.snd'
  let run := bounded_thick_count_fold_poly.comp (ctx.prod data.snd')
  let read := thick_count_lookup_poly.comp ((snd Count CT).prod (k.comp (fst Count CT)))
  exact (optionElimWithInput (body := fun (p : (ThickMomentData×SpinConditions)×ThickComponentId) tab=>
    thickCountLookup tab p.2) run (const 0) read).of_enc_eq (fun p=>by
      unfold thickRoutedCount
      let computed := boundedThickCountFold (((p.1.2,p.1.1.1.1),p.1.1.1.2),p.1.1.2)
      change N ((computed.map fun tab=>thickCountLookup tab p.2).getD 0)=
        N (computed.elim 0 (fun tab=>thickCountLookup tab p.2))
      cases computed <;> rfl)

private theorem thick_conditional_term_poly :
    ComputableInPolyTime (fun p : ((ThickMomentData×ThickComponentId)×ConditionalPolynomial)×ConditionalTerm=>
      p.2.1*(thickRoutedCount p.1.1.1 p.2.2 p.1.1.2:Int)) (encPair S T) I := by
  let env := fst S T
  let t := snd S T
  let data := env.fst'.fst'
  let k := env.fst'.snd'
  let count := thick_routed_count_poly.comp ((data.prod t.snd').prod k)
  exact intBin_mul' t.fst' (intBin_natCast.comp count)

theorem thick_conditional_sum_poly :
    ComputableInPolyTime (fun p : (ThickMomentData×ThickComponentId)×ConditionalPolynomial=>
      thickConditionalSum p.1.1 p.1.2 p.2) S I := by
  let terms := mapWithInput (f := fun (p : (ThickMomentData×ThickComponentId)×ConditionalPolynomial) (t : ConditionalTerm)=>
    t.1*(thickRoutedCount p.1.1 t.2 p.1.2:Int)) (snd (encPair MD Id) Ts) thick_conditional_term_poly
  exact (intBin_sum.comp terms).of_enc_eq (fun p=>rfl)

theorem thick_conditional_zero_poly :
    ComputableInPolyTime (fun p : (ThickMomentData×ThickComponentId)×ConditionalPolynomial=>
      thickConditionalZero p.1.1 p.1.2 p.2) S B := by
  let ts := snd (encPair MD Id) Ts
  let square := conditional_product_poly.comp (ts.prod ts)
  let value := thick_conditional_sum_poly.comp ((fst (encPair MD Id) Ts).prod square)
  exact beq value (const 0)

theorem thick_component_moment_poly :
    ComputableInPolyTime (fun p : (((Ramps×Nat)×GridRows)×ThickMomentData)×ThickComponentId=>
      thickComponentMoment p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) M OB := by
  let env := fst P Id
  let k := snd P Id
  let rs := env.fst'.fst'.fst'
  let radius := intBin_natCast.comp env.fst'.fst'.snd'
  let rows := env.fst'.snd'
  let data := env.snd'
  let lo := intBin_add' k.snd'.fst' radius
  let hi := intBin_sub' (intBin_sub' k.snd'.snd' (const 1)) radius
  let range := lo.prod hi
  let pass := profile_hull_unbroken_poly.comp
    (rs.prod ((intBin_add' k.fst' lo).prod (intBin_add' k.fst' hi)))
  let ts := fine_error_polynomial_poly.comp ((rs.prod rows).prod (k.fst'.prod range))
  let check := thick_conditional_zero_poly.comp ((data.prod k).prod ts)
  exact (pass.ite ((optionSome B).comp check) (const none)).of_enc_eq (fun p=>rfl)

private theorem thick_component_decisions_poly :
    ComputableInPolyTime (fun p : (((Ramps×Nat)×GridRows)×ThickMomentData)×UnitFiberTable=>
      (thickComponentStates p.2).map (thickComponentMoment p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2))
      (encPair P Tab) Obs := by
  let each := thick_component_moment_poly.comp (((fst (encPair P Tab) Id).fst').prod (snd (encPair P Tab) Id))
  let states := thick_component_states_poly.comp (snd P Tab)
  exact mapWithInput (f := fun (p : (((Ramps×Nat)×GridRows)×ThickMomentData)×UnitFiberTable) (k : ThickComponentId)=>
    thickComponentMoment p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 k) states each

theorem thick_moment_table_check_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×List Int)×GridRows=>
      thickMomentTableCheck p.1.1.1 p.1.1.2 p.1.2 p.2) A OB := by
  let env := fst Geo Es
  let rows := snd Geo Es
  let data := thick_moment_data_poly
  let ready := thick_data_ready_poly.comp data
  let tab := thick_grid_prepare_poly.comp (env.fst'.prod (env.snd'.prod rows))
  let p := fst A Tab
  let arg := ((p.fst'.fst'.prod p.snd').prod (data.comp p)).prod (snd A Tab)
  let merge := merge_decisions_poly.comp (thick_component_decisions_poly.comp arg)
  let check := optionElimWithInput (body := fun (p : ((Ramps×Nat)×List Int)×GridRows) (tab : UnitFiberTable)=>
    mergeDecisions ((thickComponentStates tab).map (thickComponentMoment p.1.1.1 p.1.1.2 p.2
      (thickMomentData p.1.1.1 p.1.1.2 p.1.2 p.2)))) tab (const none) merge
  exact (ready.ite check (const none)).of_enc_eq (fun p=>by
    unfold thickMomentTableCheck thickGridPrepare
    let ready := thickDataReady (thickMomentData p.1.1.1 p.1.1.2 p.1.2 p.2)
    let result := boundedUnitFiberRunRadius ((((thickFiberCap p.1.1.1,p.1.2),
      jointRadius (gridFiberVectors p.2)+p.1.1.2+1),p.1.1.2),gridFiberVectors p.2)
    change OB (if ready then result.bind _ else none)=OB (if ready then result.elim none _ else none)
    cases ready <;> cases result <;> rfl)

theorem thick_moment_check_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×Nat)×GridRows=>
      thickMomentCheck p.1.1.1 p.1.1.2 p.1.2 p.2) (encPair (encPair (encPair R U) N) Es) OB := by
  let H := encPair (encPair (encPair R U) N) Es
  let ST := encList (encPair I (encOption V))
  let env := fst (encPair (encPair R U) N) Es
  let rows := snd (encPair (encPair R U) N) Es
  let first := capped_score_run_poly.comp (env.fst'.snd'.prod (grid_fiber_vectors_poly.comp rows))
  let p := fst H ST
  let keys := (map (fst I (encOption V))).comp (snd H ST)
  let data := ((p.fst'.fst'.fst'.prod p.fst'.snd').prod keys).prod p.snd'
  let body := thick_moment_table_check_poly.comp data
  exact (optionElimWithInput
    (body := fun (p : ((Ramps×Nat)×Nat)×GridRows) (tab : ScoreRangeTable)=>
      thickMomentTableCheck p.1.1.1 p.1.2 (tab.map Prod.fst) p.2)
    first (const none) body).of_enc_eq (fun p=>by
      unfold thickMomentCheck
      let result := cappedScoreRun p.1.1.2 (gridFiberVectors p.2)
      change OB (result.bind _) = OB (result.elim none _)
      cases result <;> rfl)

#print axioms thick_routed_count_poly
#print axioms thick_conditional_zero_poly
#print axioms thick_moment_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

