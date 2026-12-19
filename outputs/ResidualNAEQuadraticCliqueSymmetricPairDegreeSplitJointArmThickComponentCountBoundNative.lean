import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountBound
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountNative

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
private abbrev Id := encPair I V
private abbrev Ids := encList Id
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev Es := encList (encPair N V)
private abbrev E := encPair N V
private abbrev TR := encPair I Vs
private abbrev Tab := encList TR
private abbrev Data := encPair Tab Ids
private abbrev OD := encOption Data
private abbrev Layer := encPair E OD
private abbrev Layers := encList Layer
private abbrev Row := encPair Id N
private abbrev CT := encList Row
private abbrev OCT := encOption CT
private abbrev R := encList (encPair N N)
private abbrev Is := encList I
private abbrev Ctx := encPair (encPair Ds N) CT
private abbrev Step := encPair (encPair Ctx OCT) Layer
private abbrev Q := encPair Step CT
private abbrev W := encPair Q Data
private abbrev Run := encPair Ctx Layers
private abbrev Geo := encPair (encPair R N) Is
private abbrev A := encPair Geo Es
private abbrev X := encPair Geo (encPair E Es)
private abbrev Req := encPair A Ds

theorem thick_prepare_layer_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×List Int)×(GridRow×GridRows)=>
      thickPrepareLayer p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) X Layer := by
  let env := fst Geo (encPair E Es)
  let row := snd Geo (encPair E Es)
  let rows := cons' row.fst' row.snd'
  let ready := thick_grid_prepare_poly.comp (env.fst'.prod (env.snd'.prod rows))
  let tab := snd X Tab
  let value := (optionSome Data).comp (tab.prod (thick_component_states_poly.comp tab))
  let opt := optionElimWithInput (body := fun (_ : ((Ramps×Nat)×List Int)×(GridRow×GridRows)) tab=>
    some (tab,thickComponentStates tab)) ready (const none) value
  exact (row.fst'.prod opt).of_enc_eq (fun p=>by
    unfold thickPrepareLayer thickGridPrepare
    change Layer (p.2.1,(boundedUnitFiberRunRadius _).map _) =
      Layer (p.2.1,(boundedUnitFiberRunRadius _).elim none (fun tab=>some (tab,thickComponentStates tab)))
    cases boundedUnitFiberRunRadius _ <;> rfl)

private theorem thick_prepare_layers_tails (rs : Ramps) (radius : Nat) (keys : List Int) (rows : GridRows) :
    thickPrepareLayers rs radius keys rows=
      (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails rows).map
        (fun p=>thickPrepareLayer rs radius keys p.1 p.2) := by
  induction rows with
  | nil => rfl
  | cons d rows ih =>
    have eq : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (d::rows)=
        (d,rows)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails rows := by
      simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
        List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
      rfl
    rw [thickPrepareLayers,eq,List.map_cons,ih]

private theorem thick_grid_tails_poly :
    ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α:=GridRow))
      Es (encList (encPair E Es)) := by
  let ix := encPair E U
  let f := fst Es ix
  let i := snd Es ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f := fun (ds : GridRows) (t : GridRow×Nat)=>(t.1,ds.drop (t.2+1)))
    (zipIdx E) (i.fst'.prod drop)

theorem thick_prepare_layers_poly :
    ComputableInPolyTime (fun p : ((Ramps×Nat)×List Int)×GridRows=>
      thickPrepareLayers p.1.1.1 p.1.1.2 p.1.2 p.2) A Layers := by
  let tails := thick_grid_tails_poly.comp (snd Geo Es)
  let row := snd A (encPair E Es)
  let ctx := (fst A (encPair E Es)).fst'
  let each := thick_prepare_layer_poly.comp (ctx.prod row)
  exact (mapWithInput (f := fun (p : ((Ramps×Nat)×List Int)×GridRows) (row : GridRow×GridRows)=>
    thickPrepareLayer p.1.1.1 p.1.1.2 p.1.2 row.1 row.2) tails each).of_enc_eq
    (fun p=>by rw [thick_prepare_layers_tails]; rfl)

theorem bounded_thick_count_step_poly :
    ComputableInPolyTime (fun p : (ThickCountContext×Option ThickCountTable)×ThickPreparedLayer=>
      boundedThickCountStep p.1.1 p.1.2 p.2) Step OCT := by
  let env := fst Q Data
  let layer := snd Q Data
  let req := env.fst'
  let ctx := req.fst'.fst'
  let old := env.snd'
  let stage := req.snd'
  let out := thick_count_step_for_poly.comp ((((ctx.fst'.fst'.prod stage.fst').prod layer.fst').prod old).prod layer.snd')
  let guard := allWithInput (test := fun (p : (((ThickCountContext×Option ThickCountTable)×ThickPreparedLayer)×ThickCountTable)×
      (UnitFiberTable×List ThickComponentId)) (row : ThickComponentId×Nat)=>decide (row.2≤p.1.1.1.1.1.2)) out
    (binary_le' (snd W Row).snd' (ctx.fst'.snd'.comp (fst W Row)))
  have inner : ComputableInPolyTime (fun p : (((ThickCountContext×Option ThickCountTable)×ThickPreparedLayer)×ThickCountTable)×
      (UnitFiberTable×List ThickComponentId)=>
      let out := thickCountStepFor p.1.1.1.1.1.1 p.1.1.2.1 p.2.1 p.1.2 p.2.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.1.1.2)) then some out else none) W OCT :=
    guard.ite ((optionSome CT).comp out) (const none)
  have body : ComputableInPolyTime (fun p : ((ThickCountContext×Option ThickCountTable)×ThickPreparedLayer)×ThickCountTable=>
      p.1.2.2.bind fun layer=>
        let out := thickCountStepFor p.1.1.1.1.1 p.1.2.1 layer.1 p.2 layer.2
        if out.all (fun row=>decide (row.2≤p.1.1.1.1.2)) then some out else none) Q OCT := by
    exact (optionElimWithInput (body := fun (p : ((ThickCountContext×Option ThickCountTable)×ThickPreparedLayer)×ThickCountTable) (layer : UnitFiberTable×List ThickComponentId)=>
      let out := thickCountStepFor p.1.1.1.1.1 p.1.2.1 layer.1 p.2 layer.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.1.2)) then some out else none)
      (fst Step CT).snd'.snd' (const none) inner).of_enc_eq (fun p=>by cases p.1.2.2 <;> rfl)
  exact (optionElimWithInput (body := fun (p : (ThickCountContext×Option ThickCountTable)×ThickPreparedLayer) (old : ThickCountTable)=>
    p.2.2.bind fun layer=>
      let out := thickCountStepFor p.1.1.1.1 p.2.1 layer.1 old layer.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.2)) then some out else none)
    (fst (encPair Ctx OCT) Layer).snd' (const none) body).of_enc_eq (fun p=>by
      unfold boundedThickCountStep
      cases p.1.2 <;> rfl)

private def thickCountStateBound (n : Nat) : Nat := n*(2*(3*n+1)+1)+1

private theorem thick_count_state_bound_poly : PolyBounded
    (fun p : ThickCountContext×List ThickPreparedLayer=>(Run p).length) (fun p=>thickCountStateBound (Run p).length) := by
  unfold thickCountStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul PolyBounded.self).add (.const 1))).add (.const 1))).add (.const 1)

private theorem bounded_thick_count_growth (p : ThickCountContext×List ThickPreparedLayer)
    (st : Option ThickCountTable) (stage : ThickPreparedLayer) (mem : stage∈p.2.reverse) :
    (OCT (boundedThickCountStep p.1 st stage)).length≤(OCT st).length+thickCountStateBound (Run p).length := by
  let n := (Run p).length
  have lm : (N p.1.1.2).length≤n :=
    ((length_le_encPair_right Ds N p.1.1).trans (length_le_encPair_left (encPair Ds N) CT p.1)).trans
      (length_le_encPair_left Ctx Layers p)
  have stageSize : (Layer stage).length≤n := by
    have h : (Layer stage).length∈p.2.map (fun x=>(Layer x).length) := List.mem_map_of_mem (List.mem_reverse.mp mem)
    exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ h).trans (sum_length_le_length_encList Layer _)).trans
      (length_le_encPair_right Ctx Layers p)
  cases st with
  | none => simp [boundedThickCountStep,encOption_none]
  | some old =>
    rcases stage with ⟨d,_ | layer⟩
    · simp [boundedThickCountStep,encOption_none]
    · have layerBits : (Data layer).length≤n := by
        have le := (length_le_encPair_right E OD (d,some layer)).trans stageSize
        rw [encOption_some,List.length_cons] at le
        omega
      have keysBits : (Ids layer.2).length≤n := (length_le_encPair_right Tab Ids layer).trans layerBits
      have cnt : layer.2.length≤n := (length_le_length_encList Id _).trans keysBits
      let out := thickCountStepFor p.1.1.1 d layer.1 old layer.2
      change (OCT (if out.all (fun row=>decide (row.2≤p.1.1.2)) then some out else none)).length≤_
      split
      next pass =>
        have rowSize (row : ThickComponentId×Nat) (used : row∈out) : (Row row).length≤3*n+1 := by
          have key : row.1∈layer.2 := by
            obtain ⟨k,hm,rfl⟩ := List.mem_map.mp used
            exact hm
          have keySize : (Id row.1).length≤n := by
            have h : (Id row.1).length∈layer.2.map (fun x=>(Id x).length) := List.mem_map_of_mem key
            exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ h).trans (sum_length_le_length_encList Id _)).trans keysBits
          have maxVal : row.2≤p.1.1.2 := of_decide_eq_true (List.all_eq_true.mp pass row used)
          have valSize : (N row.2).length≤n := (length_encNat_mono maxVal).trans lm
          rw [length_encPair]
          omega
        have len : out.length≤n := by simpa [out,thickCountStepFor] using cnt
        have size := (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
        change (CT out).length≤n*(2*(3*n+1)+1) at size
        rw [encOption_some,List.length_cons]
        change (CT out).length+1≤(OCT (some old)).length+thickCountStateBound n
        unfold thickCountStateBound
        omega
      next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_thick_count_fold_poly : ComputableInPolyTime boundedThickCountFold Run OCT := by
  let ctx := fst Ctx Layers
  let start := (optionSome CT).comp ctx.snd'
  let run := foldlWith_of_bounded_growth (step := boundedThickCountStep) ctx
    ((listReverse Layer).comp (snd Ctx Layers)) start bounded_thick_count_step_poly
    thick_count_state_bound_poly bounded_thick_count_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedThickCountFold,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem computed_thick_count_table_poly :
    ComputableInPolyTime (fun p : (((Ramps×Nat)×List Int)×GridRows)×SpinConditions=>
      computedThickCountTable p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) Req OCT := by
  let env := fst A Ds
  let cs := snd A Ds
  let radius := env.fst'.fst'.snd'
  let keys := env.fst'.snd'
  let lim := binary_pow' (const 3) ((length_list E).comp env.snd')
  let base := unit_fiber_start_radius_poly.comp (keys.prod radius)
  let start := thick_count_start_poly.comp (base.prod radius)
  let layers := thick_prepare_layers_poly.comp env
  exact bounded_thick_count_fold_poly.comp (((cs.prod lim).prod start).prod layers)

#print axioms thick_prepare_layers_poly
#print axioms bounded_thick_count_fold_poly
#print axioms computed_thick_count_table_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

