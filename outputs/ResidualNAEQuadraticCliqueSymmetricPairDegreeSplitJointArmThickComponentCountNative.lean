import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentCountDP
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickComponentRouteNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmConditionalSpinCountNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1000000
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
private abbrev OId := encOption Id
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev E := encPair N V
private abbrev Es := encList E
private abbrev TR := encPair I Vs
private abbrev Tab := encList TR
private abbrev Row := encPair Id N
private abbrev CT := encList Row
private abbrev P := encPair (encPair Tab N) V
private abbrev K := encPair (encPair (encPair Tab V) I) Id
private abbrev C := encPair (encPair Ds E) Tab
private abbrev H := encPair (encPair C I) Id
private abbrev F := encPair (encPair (encPair C I) CT) Id
private abbrev S := encPair (encPair C CT) Ids

theorem thick_component_states_poly : ComputableInPolyTime thickComponentStates Tab Ids := by
  have row : ComputableInPolyTime (fun r : Int×List FieldInterval=>r.2.map fun p=>(r.1,p)) TR Ids :=
    mapWithInput (f := fun (r : Int×List FieldInterval) p=>(r.1,p)) (snd I Vs)
      ((fst TR V).fst'.prod (snd TR V))
  let all := flatMapWithInput (f := fun (_ : UnitFiberTable) r=>r.2.map fun p=>(r.1,p)) id'
    (row.comp (snd Tab TR))
  exact (CanonicalResidual.AutarkyProfile.dedup_poly Id).comp all

theorem thick_point_component_poly :
    ComputableInPolyTime (fun p : (UnitFiberTable×Nat)×JointPoint=>
      thickPointComponent p.1.1 p.1.2 p.2.1 p.2.2) P OId := by
  let env := fst (encPair Tab N) V
  let point := snd (encPair Tab N) V
  let radius := intBin_natCast.comp env.snd'
  let z := point.snd'
  let q := point.fst'
  let ps := unit_fiber_lookup_poly.comp (env.fst'.prod q)
  let source := (intBin_sub' z radius).prod (intBin_add' (intBin_add' z radius) (const 1))
  let target := thick_component_target_poly.comp ((ps.prod source).prod (const 0))
  let yes := (optionSome Id).comp ((q.comp (fst P V)).prod (snd P V))
  exact (optionElimWithInput (body := fun (p : (UnitFiberTable×Nat)×JointPoint) t=>some (p.2.1,t))
    target (const none) yes).of_enc_eq (fun p=>by
      unfold thickPointComponent
      change OId ((thickComponentTarget (unitFiberLookup p.1.1 p.2.1) (p.2.2-(p.1.2:Int),p.2.2+(p.1.2:Int)+1) 0).map _)=
        OId ((thickComponentTarget (unitFiberLookup p.1.1 p.2.1) (p.2.2-(p.1.2:Int),p.2.2+(p.1.2:Int)+1) 0).elim none _)
      cases thickComponentTarget _ _ _ <;> rfl)

theorem thick_route_component_poly :
    ComputableInPolyTime (fun p : ((UnitFiberTable×JointPoint)×Int)×ThickComponentId=>
      thickRouteComponent p.1.1.1 p.1.1.2 p.1.2 p.2) K OId := by
  let env := fst (encPair (encPair Tab V) I) Id
  let k := snd (encPair (encPair Tab V) I) Id
  let v := env.fst'.snd'
  let spin := env.snd'
  let q := intBin_add' k.fst' (intBin_mul' v.fst' spin)
  let shift := intBin_mul' v.snd' spin
  let ps := unit_fiber_lookup_poly.comp (env.fst'.fst'.prod q)
  let target := thick_component_target_poly.comp ((ps.prod k.snd').prod shift)
  let yes := (optionSome Id).comp ((q.comp (fst K V)).prod (snd K V))
  exact (optionElimWithInput
    (body := fun (p : ((UnitFiberTable×JointPoint)×Int)×ThickComponentId) t=>some (p.2.1+p.1.1.2.1*p.1.2,t))
    target (const none) yes).of_enc_eq (fun p=>by
      unfold thickRouteComponent
      let q := p.2.1+p.1.1.2.1*p.1.2
      let found := thickComponentTarget (unitFiberLookup p.1.1.1 q) p.2.2 (p.1.1.2.2*p.1.2)
      change OId (found.map (fun t=>(q,t)))=OId (found.elim none (fun t=>some (q,t)))
      cases found <;> rfl)

theorem thick_count_lookup_poly :
    ComputableInPolyTime (fun p : ThickCountTable×ThickComponentId=>thickCountLookup p.1 p.2) (encPair CT Id) N := by
  let A := encPair CT Id
  let env := fst A Row
  let row := snd A Row
  let found := findWithInput (test := fun (p : ThickCountTable×ThickComponentId) e=>e.1==p.2)
    (fst CT Id) (beq row.fst' env.snd')
  exact (optionElimWithInput (body := fun (_ : ThickCountTable×ThickComponentId) e=>e.2)
    found (const 0) row.snd').of_enc_eq (fun p=>by
      unfold thickCountLookup
      cases p.1.find? (fun e=>e.1==p.2) <;> rfl)

theorem thick_count_start_poly :
    ComputableInPolyTime (fun p : UnitFiberTable×Nat=>thickCountStart p.1 p.2) (encPair Tab N) CT := by
  let A := encPair Tab N
  let env := fst A Id
  let k := snd A Id
  let actual := thick_point_component_poly.comp (env.prod (const (encOut:=V) (0,0)))
  let test := beq actual ((optionSome Id).comp k)
  exact mapWithInput (f := fun (p : UnitFiberTable×Nat) k=>(k,if thickPointComponent p.1 p.2 0 0==some k then 1 else 0))
    (thick_component_states_poly.comp (fst Tab N)) (k.prod (test.ite (const 1) (const 0)))

theorem thick_branch_some_poly :
    ComputableInPolyTime (fun p : (((SpinConditions×GridRow)×UnitFiberTable)×Int)×ThickComponentId=>
      thickBranchKey p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 (some p.2)) H OId := by
  let env := fst (encPair C I) Id
  let k := snd (encPair C I) Id
  let d := env.fst'.fst'.snd'
  let cs := env.fst'.fst'.fst'
  let tab := env.fst'.snd'
  let spin := env.snd'
  let allow := spin_allows_poly.comp (cs.prod (d.fst'.prod spin))
  let route := thick_route_component_poly.comp (((tab.prod d.snd').prod spin).prod k)
  exact (allow.ite route (const none)).of_enc_eq (fun p=>by simp [thickBranchKey])

private theorem thick_branch_contribution_poly :
    ComputableInPolyTime (fun p : (((((SpinConditions×GridRow)×UnitFiberTable)×Int)×ThickCountTable)×ThickComponentId)×
      (ThickComponentId×Nat)=>
      if thickBranchKey p.1.1.1.1.1.1 p.1.1.1.1.1.2 p.1.1.1.1.2 p.1.1.1.2 (some p.2.1)==some p.1.2
      then p.2.2 else 0) (encPair F Row) N := by
  let env := fst F Row
  let row := snd F Row
  let dest := env.snd'
  let route := thick_branch_some_poly.comp (env.fst'.fst'.prod row.fst')
  let test := beq route ((optionSome Id).comp dest)
  exact (test.ite row.snd' (const 0)).of_enc_eq (fun p=>rfl)

theorem thick_branch_count_poly :
    ComputableInPolyTime (fun p : ((((SpinConditions×GridRow)×UnitFiberTable)×Int)×ThickCountTable)×ThickComponentId=>
      thickBranchCount p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 p.1.2 p.2) F N := by
  let mapped := mapWithInput
    (f := fun (p : ((((SpinConditions×GridRow)×UnitFiberTable)×Int)×ThickCountTable)×ThickComponentId) (row : ThickComponentId×Nat)=>
      if thickBranchKey p.1.1.1.1.1 p.1.1.1.1.2 p.1.1.1.2 p.1.1.2 (some row.1)==some p.2 then row.2 else 0)
    (fst (encPair (encPair C I) CT) Id).snd' thick_branch_contribution_poly
  exact (binary_sum.comp mapped).of_enc_eq (fun p=>rfl)

theorem thick_count_step_for_poly :
    ComputableInPolyTime (fun p : (((SpinConditions×GridRow)×UnitFiberTable)×ThickCountTable)×List ThickComponentId=>
      p.2.map fun k=>(k,thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 0 p.1.2 k+
        thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 1 p.1.2 k+
        thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 (-1) p.1.2 k)) S CT := by
  let env := fst S Id
  let k := snd S Id
  let data := env.fst'.fst'
  let prev := env.fst'.snd'
  let run (v : Int) := thick_branch_count_poly.comp (((data.prod (const (encOut:=I) v)).prod prev).prod k)
  let value := binary_add' (binary_add' (run 0) (run 1)) (run (-1))
  exact mapWithInput (f := fun (p : (((SpinConditions×GridRow)×UnitFiberTable)×ThickCountTable)×List ThickComponentId) (k : ThickComponentId)=>
    (k,thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 0 p.1.2 k+
        thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 1 p.1.2 k+
        thickBranchCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 (-1) p.1.2 k))
    (snd (encPair C CT) Ids) (k.prod value)

#print axioms thick_component_states_poly
#print axioms thick_count_step_for_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

