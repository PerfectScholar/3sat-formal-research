import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignHullRunNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmSignPairCountDP
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Is := encList I
private abbrev O := encOption Is
private abbrev H := encPair V O
private abbrev Hs := encList H
private abbrev OH := encOption H
private abbrev RR := encPair N N
private abbrev R := encList RR
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev P := encPair H H
private abbrev Ps := encList P
private abbrev OP := encOption P
private abbrev Row := encPair P N
private abbrev Tab := encList Row
private abbrev T := encPair (encPair R Hs) H
private abbrev Rt := encPair (encPair (encPair R I) Hs) (encPair I H)
private abbrev C := encPair (encPair R Hs) (encPair Ds D)
private abbrev F := encPair (encPair C V) P
private abbrev G := encPair (encPair (encPair C V) Tab) P
private abbrev S := encPair (encPair C Tab) Ps

theorem normalized_sign_hull_target_poly :
    ComputableInPolyTime (fun p : (Ramps×List SignHullSummary)×SignHullSummary=>
      normalizedSignHullTarget p.1.1 p.1.2 p.2) T OH := by
  let env := fst (encPair R Hs) H
  let h := snd (encPair R Hs) H
  let ks := positive_sign_knots_poly.comp env.fst'
  let key := sign_knot_index_poly.comp (ks.prod h.fst'.fst')
  let group := grouped_sign_hull_poly.comp ((ks.prod key).prod env.snd')
  let merged := snd T H
  let absent := beq merged.snd' (const (encOut:=O) none)
  let single := singleton_sign_hull_poly.comp (fst T H).snd'.fst'.fst'
  let result := (optionSome H).comp (absent.ite merged single)
  exact (optionElimWithInput (body:=fun (p : (Ramps×List SignHullSummary)×SignHullSummary) (g : SignHullSummary)=>
    some (if g.2.isNone then g else singletonSignHull p.2.1.1))
    group (const (encOut:=OH) none) (result.of_enc_eq (fun p=>by
      simp only [Function.comp_apply]
      cases e : p.2.2 <;> simp [e]))).of_enc_eq
    (fun p=>by
      simp only [Function.comp_apply]
      unfold normalizedSignHullTarget
      dsimp only
      cases groupedSignHull (positiveSignKnots p.1.1) (signKnotIndex (positiveSignKnots p.1.1) p.2.1.1) p.1.2 <;> rfl)

theorem sign_hull_target_poly :
    ComputableInPolyTime (fun p : ((Ramps×Int)×List SignHullSummary)×(Int×SignHullSummary)=>
      signHullTarget p.1.1.1 p.1.1.2 p.1.2 p.2.1 p.2.2) Rt OH := by
  let env := fst (encPair (encPair R I) Hs) (encPair I H)
  let shifted := shift_sign_hulls_poly.comp (env.fst'.snd'.prod env.snd')
  let h := shift_sign_hull_poly.comp (snd (encPair (encPair R I) Hs) (encPair I H))
  exact normalized_sign_hull_target_poly.comp ((env.fst'.fst'.prod shifted).prod h)

theorem sign_pair_states_poly : ComputableInPolyTime signPairStates Hs Ps := by
  let inner := mapWithInput (f:=fun (p : List SignHullSummary×SignHullSummary) b=>(p.2,b))
    (fst Hs H) ((fst (encPair Hs H) H).snd'.prod (snd (encPair Hs H) H))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly P).comp (
    flatMapWithInput (f:=fun (hs : List SignHullSummary) a=>hs.map fun b=>(a,b)) id' inner)

theorem midpoint_choice_poly : ComputableInPolyTime midpointChoice V I :=
  ((beq (fst I I) (snd I I)).ite (fst I I) (const 0)).of_enc_eq (fun p=>by simp [midpointChoice])

theorem sign_pair_branch_some_poly :
    ComputableInPolyTime (fun p : (((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairState=>
      signPairBranchKey p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.1.2 (some p.2)) F OP := by
  let env := fst (encPair C V) P
  let k := snd (encPair C V) P
  let rs := env.fst'.fst'.fst'
  let hs := env.fst'.fst'.snd'
  let cs := env.fst'.snd'.fst'
  let d := env.fst'.snd'.snd'
  let b := env.snd'
  let allow := spin_allows_poly.comp (cs.prod (d.fst'.prod (midpoint_choice_poly.comp b)))
  let route := (rs.prod d.snd').prod hs
  let a := sign_hull_target_poly.comp (route.prod ((intBin_mul' d.snd' b.fst').prod k.fst'))
  let c := sign_hull_target_poly.comp (route.prod ((intBin_mul' d.snd' b.snd').prod k.snd'))
  let pair := (optionSome P).comp ((fst (encPair F H) H).snd'.prod (snd (encPair F H) H))
  have inner : ComputableInPolyTime (fun p : ((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairState)×SignHullSummary=>
      (signHullTarget p.1.1.1.1.1 p.1.1.1.2.2.2 p.1.1.1.1.2 (p.1.1.1.2.2.2*p.1.1.2.2) p.1.2.2).map (fun z=>(p.2,z)))
      (encPair F H) OP :=
    (optionElimWithInput (body:=fun (p : ((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairState)×SignHullSummary)
      (z : SignHullSummary)=>some (p.2,z)) (c.comp (fst F H)) (const (encOut:=OP) none) pair).of_enc_eq
      (fun p=>by simp only [Function.comp_apply]; cases signHullTarget _ _ _ _ _ <;> rfl)
  let both := optionElimWithInput (body:=fun (p : (((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairState) (x : SignHullSummary)=>
      (signHullTarget p.1.1.1.1 p.1.1.2.2.2 p.1.1.1.2 (p.1.1.2.2.2*p.1.2.2) p.2.2).map (fun z=>(x,z)))
      a (const (encOut:=OP) none) inner
  exact (allow.ite both (const none)).of_enc_eq (fun p=>by
    unfold signPairBranchKey
    simp only [Function.comp_apply,Option.bind_some]
    cases spinAllows _ _ _ <;> cases signHullTarget _ _ _ _ _ <;> rfl)

private theorem sign_pair_branch_contribution_poly :
    ComputableInPolyTime (fun p : (((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairCountTable)×SignPairState)×
      (SignPairState×Nat)=>
      if signPairBranchKey p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2.1 p.1.1.1.1.2.2 p.1.1.1.2 (some p.2.1)==some p.1.2
      then p.2.2 else 0) (encPair G Row) N := by
  let env := fst G Row
  let row := snd G Row
  let route := sign_pair_branch_some_poly.comp (env.fst'.fst'.prod row.fst')
  let test := beq route ((optionSome P).comp env.snd')
  exact test.ite row.snd' (const 0)

theorem sign_pair_branch_count_poly :
    ComputableInPolyTime (fun p : ((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairCountTable)×SignPairState=>
      signPairBranchCount p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 p.1.2 p.2) G N :=
  binary_sum.comp (mapWithInput
    (f:=fun (p : ((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×(Int×Int))×SignPairCountTable)×SignPairState)
      (row : SignPairState×Nat)=>if signPairBranchKey p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 p.1.1.2 (some row.1)==some p.2 then row.2 else 0)
    (fst (encPair (encPair C V) Tab) P).snd' sign_pair_branch_contribution_poly)

theorem sign_pair_count_step_poly :
    ComputableInPolyTime (fun p : (((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×SignPairCountTable)×List SignPairState=>
      signPairCountStep p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 p.2 p.1.2) S Tab := by
  let env := fst S P
  let k := snd S P
  let data := env.fst'.fst'
  let prev := env.fst'.snd'
  let count := sign_pair_branch_count_poly.comp ((((data.comp (fst (encPair S P) V)).prod (snd (encPair S P) V)).prod (prev.comp (fst (encPair S P) V))).prod (k.comp (fst (encPair S P) V)))
  let value := binary_sum.comp (mapWithInput
    (f:=fun (p : ((((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×SignPairCountTable)×List SignPairState)×SignPairState) b=>
      signPairBranchCount p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2.1 p.1.1.1.2.2 b p.1.1.2 p.2)
    (const (encOut:=encList V) signPairBranches) count)
  exact mapWithInput
    (f:=fun (p : (((Ramps×List SignHullSummary)×(SpinConditions×(Nat×Int)))×SignPairCountTable)×List SignPairState) (k : SignPairState)=>
      (k,(signPairBranches.map fun b=>signPairBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2.1 p.1.1.2.2 b p.1.2 k).sum))
    (snd (encPair C Tab) Ps) (k.prod value)

#print axioms sign_pair_branch_some_poly
#print axioms sign_pair_count_step_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
