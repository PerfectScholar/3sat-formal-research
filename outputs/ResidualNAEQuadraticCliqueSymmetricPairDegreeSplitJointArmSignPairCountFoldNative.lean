import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountFold
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev V := encPair I I
private abbrev Is := encList I
private abbrev H := encPair V (encOption Is)
private abbrev Hs := encList H
private abbrev R := encList (encPair N N)
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev P := encPair H H
private abbrev Ps := encList P
private abbrev Row := encPair P N
private abbrev Tab := encList Row
private abbrev OT := encOption Tab
private abbrev Data := encPair Hs Ps
private abbrev OD := encOption Data
private abbrev Layer := encPair D OD
private abbrev Layers := encList Layer
private abbrev A := encPair R Ds
private abbrev X := encPair R (encPair D Ds)
private abbrev J := encPair X Hs
private abbrev Ctx := encPair (encPair R Ds) N
private abbrev Step := encPair (encPair Ctx OT) Layer
private abbrev Q := encPair Step Tab
private abbrev W := encPair Q Data
private abbrev Run := encPair Ctx Layers
private abbrev Req := encPair A Ds

theorem sign_pair_prepare_layer_poly :
    ComputableInPolyTime (fun p : Ramps×((Nat×Int)×Charges)=>signPairPrepareLayer p.1 p.2.1 p.2.2)
      X Layer := by
  let rs := fst R (encPair D Ds)
  let data := snd R (encPair D Ds)
  let weights := (map (snd N I)).comp data.snd'
  let geo := sign_hull_run_poly.comp (rs.prod weights)
  let env := fst X Hs
  let old := snd X Hs
  let next := sign_hull_step_poly.comp ((env.fst'.prod env.snd'.fst'.snd').prod old)
  let t := snd J Hs
  let result := (optionSome Data).comp ((fst J Hs).snd'.prod (sign_pair_states_poly.comp t))
  have body : ComputableInPolyTime (fun p : (Ramps×((Nat×Int)×Charges))×List SignHullSummary=>
      (signHullStep p.1.1 p.1.2.1.2 p.2).map fun next=>(p.2,signPairStates next)) J OD :=
    (optionElimWithInput (body:=fun (p : (Ramps×((Nat×Int)×Charges))×List SignHullSummary) (next : List SignHullSummary)=>
      some (p.2,signPairStates next)) next (const (encOut:=OD) none) result).of_enc_eq
      (fun p=>by simp only [Function.comp_apply]; cases signHullStep p.1.1 p.1.2.1.2 p.2 <;> rfl)
  let opt := optionElimWithInput (body:=fun (p : Ramps×((Nat×Int)×Charges)) (old : List SignHullSummary)=>
    (signHullStep p.1 p.2.1.2 old).map fun next=>(old,signPairStates next)) geo (const (encOut:=OD) none) body
  exact (data.fst'.prod opt).of_enc_eq (fun p=>by
    unfold signPairPrepareLayer
    simp only [Function.comp_apply]
    cases signHullRun p.1 (p.2.2.map Prod.snd) <;> rfl)

private theorem sign_pair_layers_tails (rs : Ramps) (bs : Charges) :
    signPairPrepareLayers rs bs=
      (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs).map
        (fun p=>signPairPrepareLayer rs p.1 p.2) := by
  induction bs with
  | nil => rfl
  | cons d bs ih =>
    have eq : CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (d::bs)=
        (d,bs)::CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails bs := by
      simp only [CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails,List.zipIdx_cons',List.map_cons,
        List.map_map,Function.comp_def,List.drop_succ_cons,List.drop_zero]
      rfl
    rw [signPairPrepareLayers,eq,List.map_cons,ih]

private theorem sign_pair_tails_poly :
    ComputableInPolyTime (CanonicalResidual.PhaseJoin.AffineCoverMultiplicity.tails (α:=Nat×Int))
      Ds (encList (encPair D Ds)) := by
  let ix := encPair D U
  let f := fst Ds ix
  let i := snd Ds ix
  let drop := listDropWithInput f (unary_add' i.snd' (const 1))
  exact mapWithInput (f:=fun (ds : Charges) (t : (Nat×Int)×Nat)=>(t.1,ds.drop (t.2+1)))
    (zipIdx D) (i.fst'.prod drop)

theorem sign_pair_prepare_layers_poly :
    ComputableInPolyTime (fun p : Ramps×Charges=>signPairPrepareLayers p.1 p.2) A Layers := by
  let tails := sign_pair_tails_poly.comp (snd R Ds)
  let row := snd A (encPair D Ds)
  let ctx := (fst A (encPair D Ds)).fst'
  let each := sign_pair_prepare_layer_poly.comp (ctx.prod row)
  exact (mapWithInput (f:=fun (p : Ramps×Charges) (row : (Nat×Int)×Charges)=>
    signPairPrepareLayer p.1 row.1 row.2) tails each).of_enc_eq
    (fun p=>by rw [sign_pair_layers_tails]; rfl)

theorem bounded_sign_pair_count_step_poly :
    ComputableInPolyTime (fun p : (SignPairCountContext×Option SignPairCountTable)×SignPairPrepared=>
      boundedSignPairCountStep p.1.1 p.1.2 p.2) Step OT := by
  let env := fst Q Data
  let layer := snd Q Data
  let req := env.fst'
  let ctx := req.fst'.fst'
  let old := env.snd'
  let stage := req.snd'
  let args := (ctx.fst'.fst'.prod layer.fst').prod (ctx.fst'.snd'.prod stage.fst')
  let out := sign_pair_count_step_poly.comp ((args.prod old).prod layer.snd')
  let guard := allWithInput (test:=fun (p : (((SignPairCountContext×Option SignPairCountTable)×SignPairPrepared)×SignPairCountTable)×
      (List SignHullSummary×List SignPairState)) (row : SignPairState×Nat)=>decide (row.2≤p.1.1.1.1.2)) out
    (binary_le' (snd W Row).snd' (ctx.snd'.comp (fst W Row)))
  have inner : ComputableInPolyTime (fun p : (((SignPairCountContext×Option SignPairCountTable)×SignPairPrepared)×SignPairCountTable)×
      (List SignHullSummary×List SignPairState)=>
      let out := signPairCountStep p.1.1.1.1.1.1 p.2.1 p.1.1.1.1.1.2 p.1.1.2.1 p.2.2 p.1.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.1.2)) then some out else none) W OT :=
    guard.ite ((optionSome Tab).comp out) (const none)
  have body : ComputableInPolyTime (fun p : ((SignPairCountContext×Option SignPairCountTable)×SignPairPrepared)×SignPairCountTable=>
      p.1.2.2.bind fun layer=>
        let out := signPairCountStep p.1.1.1.1.1 layer.1 p.1.1.1.1.2 p.1.2.1 layer.2 p.2
        if out.all (fun row=>decide (row.2≤p.1.1.1.2)) then some out else none) Q OT := by
    exact (optionElimWithInput (body:=fun (p : ((SignPairCountContext×Option SignPairCountTable)×SignPairPrepared)×SignPairCountTable)
      (layer : List SignHullSummary×List SignPairState)=>
      let out := signPairCountStep p.1.1.1.1.1 layer.1 p.1.1.1.1.2 p.1.2.1 layer.2 p.2
      if out.all (fun row=>decide (row.2≤p.1.1.1.2)) then some out else none)
      (fst Step Tab).snd'.snd' (const none) inner).of_enc_eq (fun p=>by cases p.1.2.2 <;> rfl)
  exact (optionElimWithInput (body:=fun (p : (SignPairCountContext×Option SignPairCountTable)×SignPairPrepared) (old : SignPairCountTable)=>
    p.2.2.bind fun layer=>
      let out := signPairCountStep p.1.1.1.1 layer.1 p.1.1.1.2 p.2.1 layer.2 old
      if out.all (fun row=>decide (row.2≤p.1.1.2)) then some out else none)
    (fst (encPair Ctx OT) Layer).snd' (const none) body).of_enc_eq (fun p=>by
      unfold boundedSignPairCountStep
      cases p.1.2 <;> rfl)

private def signPairCountStateBound (n : Nat) : Nat := n*(2*(3*n+1)+1)+1

private theorem sign_pair_count_state_bound_poly : PolyBounded
    (fun p : SignPairCountContext×List SignPairPrepared=>(Run p).length) (fun p=>signPairCountStateBound (Run p).length) := by
  unfold signPairCountStateBound
  exact (PolyBounded.self.mul (((PolyBounded.const 2).mul
    (((PolyBounded.const 3).mul PolyBounded.self).add (.const 1))).add (.const 1))).add (.const 1)

private theorem bounded_sign_pair_count_growth (p : SignPairCountContext×List SignPairPrepared)
    (st : Option SignPairCountTable) (stage : SignPairPrepared) (mem : stage∈p.2.reverse) :
    (OT (boundedSignPairCountStep p.1 st stage)).length≤(OT st).length+signPairCountStateBound (Run p).length := by
  let n := (Run p).length
  have lm : (N p.1.2).length≤n :=
    (length_le_encPair_right (encPair R Ds) N p.1).trans (length_le_encPair_left Ctx Layers p)
  have stageSize : (Layer stage).length≤n := by
    have h : (Layer stage).length∈p.2.map (fun x=>(Layer x).length) := List.mem_map_of_mem (List.mem_reverse.mp mem)
    exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ h).trans (sum_length_le_length_encList Layer _)).trans
      (length_le_encPair_right Ctx Layers p)
  cases st with
  | none => simp [boundedSignPairCountStep,encOption_none]
  | some old =>
    rcases stage with ⟨d,_ | layer⟩
    · simp [boundedSignPairCountStep,encOption_none]
    · have layerBits : (Data layer).length≤n := by
        have le := (length_le_encPair_right D OD (d,some layer)).trans stageSize
        rw [encOption_some,List.length_cons] at le
        omega
      have keysBits : (Ps layer.2).length≤n := (length_le_encPair_right Hs Ps layer).trans layerBits
      have cnt : layer.2.length≤n := (length_le_length_encList P _).trans keysBits
      let out := signPairCountStep p.1.1.1 layer.1 p.1.1.2 d layer.2 old
      change (OT (if out.all (fun row=>decide (row.2≤p.1.2)) then some out else none)).length≤_
      split
      next pass =>
        have rowSize (row : SignPairState×Nat) (used : row∈out) : (Row row).length≤3*n+1 := by
          have key : row.1∈layer.2 := by
            obtain ⟨k,hm,rfl⟩ := List.mem_map.mp used
            exact hm
          have keySize : (P row.1).length≤n := by
            have h : (P row.1).length∈layer.2.map (fun x=>(P x).length) := List.mem_map_of_mem key
            exact ((List.single_le_sum (fun _ _=>Nat.zero_le _) _ h).trans (sum_length_le_length_encList P _)).trans keysBits
          have maxVal : row.2≤p.1.2 := of_decide_eq_true (List.all_eq_true.mp pass row used)
          have valSize : (N row.2).length≤n := (length_encNat_mono maxVal).trans lm
          rw [length_encPair]
          omega
        have len : out.length≤n := by simpa [out,signPairCountStep] using cnt
        have size := (length_encList_le Row out rowSize).trans (Nat.mul_le_mul_right _ len)
        change (Tab out).length≤n*(2*(3*n+1)+1) at size
        rw [encOption_some,List.length_cons]
        change (Tab out).length+1≤(OT (some old)).length+signPairCountStateBound n
        unfold signPairCountStateBound
        omega
      next => simp only [encOption_none,List.length_nil]; omega

theorem bounded_sign_pair_count_fold_poly : ComputableInPolyTime boundedSignPairCountFold Run OT := by
  let ctx := fst Ctx Layers
  let start := const (encIn:=Run) (encOut:=OT) (some signPairCountStart)
  let run := foldlWith_of_bounded_growth (step:=boundedSignPairCountStep) ctx
    ((listReverse Layer).comp (snd Ctx Layers)) start bounded_sign_pair_count_step_poly
    sign_pair_count_state_bound_poly bounded_sign_pair_count_growth
  exact run.of_enc_eq (fun p=>by simp only [boundedSignPairCountFold,List.foldr_eq_foldl_reverse,Function.comp_def])

theorem sign_pair_count_run_poly :
    ComputableInPolyTime (fun p : (Ramps×Charges)×SpinConditions=>signPairCountRun p.1.1 p.2 p.1.2) Req OT := by
  let env := fst A Ds
  let cs := snd A Ds
  let lim := binary_pow' (const 4) ((length_list D).comp env.snd')
  let layers := sign_pair_prepare_layers_poly.comp env
  exact (bounded_sign_pair_count_fold_poly.comp (((env.fst'.prod cs).prod lim).prod layers)).of_enc_eq
    (fun p=> (congrArg OT (computed_sign_pair_count_run_exact p.1.1 p.2 p.1.2)).symm)

#print axioms sign_pair_prepare_layers_poly
#print axioms bounded_sign_pair_count_fold_poly
#print axioms sign_pair_count_run_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
