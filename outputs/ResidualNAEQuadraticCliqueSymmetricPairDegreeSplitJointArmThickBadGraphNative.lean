import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickBadGraph
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmHeadBadIntervalsNative
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberRangeQueryNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open OneSidedObjective Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev R := encList (encPair N N)
private abbrev D := encPair N I
private abbrev Ds := encList D
private abbrev S := encPair R I
private abbrev J := encPair S I
private abbrev K := encPair J N
private abbrev Row := encPair I Vs
private abbrev Tab := encList Row
private abbrev OB := encOption B
private abbrev Obs := encList OB
private abbrev A := encPair K Vs
private abbrev G := encPair K Tab
private abbrev F := encPair K Row
private abbrev H := encPair S Vs

theorem thick_bad_ranges_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×Nat)×(Int×List FieldInterval)=>
      thickBadRanges p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) F Vs := by
  let env := fst F V
  let interval := snd F V
  let spec := env.fst'
  let range := eroded_range_poly.comp (spec.snd'.prod interval)
  let l := spec.fst'.snd'.prod env.snd'.fst'
  let req := (spec.fst'.fst'.prod l).prod range
  let each := head_bad_ranges_poly.comp req
  let mapped := mapWithInput (f := fun (p : (((Ramps×Int)×Int)×Nat)×(Int×List FieldInterval)) i=>
    let range := erodedRange p.1.2 i
    headBadRanges p.1.1.1.1 p.1.1.1.2 (p.1.1.2,p.2.1) range.1 range.2)
    (snd K Row).snd' each
  exact ((flatten V).comp mapped).of_enc_eq (fun p=>by simp [thickBadRanges,List.flatMap_def])

theorem thick_bad_table_poly :
    ComputableInPolyTime (fun p : (((Ramps×Int)×Int)×Nat)×UnitFiberTable=>
      thickBadTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) G OB := by
  let row := snd G Row
  let spec := (fst G Row).fst'
  let ranges := thick_bad_ranges_poly.comp (spec.prod row)
  let env := fst (encPair G Row) V
  let interval := snd (encPair G Row) V
  let q := thick_fiber_range_query_poly.comp ((env.fst'.fst'.snd'.prod env.snd'.snd').prod interval)
  let each := optionElimWithInput (body := fun (_ : (((((Ramps×Int)×Int)×Nat)×UnitFiberTable)×(Int×List FieldInterval))×ScoreRange) b=>some (!b))
    q (const none) ((optionSome B).comp (bool_not.comp (snd (encPair (encPair G Row) V) B)))
  have body : ComputableInPolyTime (fun p : (((((Ramps×Int)×Int)×Nat)×UnitFiberTable)×(Int×List FieldInterval))×ScoreRange=>
    (thickFiberRangeQuery p.1.1.1.2 p.1.2.2 p.2.1 p.2.2).map Bool.not) (encPair (encPair G Row) V) OB :=
    each.of_enc_eq (fun p=>by
      change OB ((thickFiberRangeQuery p.1.1.1.2 p.1.2.2 p.2.1 p.2.2).map Bool.not) =
        OB ((thickFiberRangeQuery p.1.1.1.2 p.1.2.2 p.2.1 p.2.2).elim none (fun b=>some (!b)))
      cases thickFiberRangeQuery p.1.1.1.2 p.1.2.2 p.2.1 p.2.2 <;> rfl)
  let inner := mapWithInput (f := fun (p : ((((Ramps×Int)×Int)×Nat)×UnitFiberTable)×(Int×List FieldInterval)) i=>
    (thickFiberRangeQuery p.1.1.2 p.2.2 i.1 i.2).map Bool.not) ranges body
  let mapped := mapWithInput (f := fun (p : (((Ramps×Int)×Int)×Nat)×UnitFiberTable) (row : Int×List FieldInterval)=>
    (thickBadRanges p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 row).map fun i=>
      (thickFiberRangeQuery p.1.2 row.2 i.1 i.2).map Bool.not) (snd K Tab) inner
  exact (merge_decisions_poly.comp ((flatten OB).comp mapped)).of_enc_eq
    (fun p=>by simp [thickBadTableCheck,List.flatMap_def])

theorem thick_bad_parallel_graph_at_poly :
    ComputableInPolyTime (fun p : ThickGraphRequest=>thickBadParallelGraphAt p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2) A OB := by
  let p := fst A Tab
  let check := thick_bad_table_poly.comp (p.fst'.prod (snd A Tab))
  exact (optionElimWithInput (body := fun (p : ThickGraphRequest) table=>
    thickBadTableCheck p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 table)
    thick_graph_prepare_poly (const none) check).of_enc_eq (fun p=>by
      unfold thickBadParallelGraphAt
      cases thickGraphPrepare _ _ _ _ _ <;> rfl)

theorem thick_bad_head_graph_poly :
    ComputableInPolyTime (fun p : (Ramps×Int)×List JointPoint=>
      thickBadHeadGraphSearch p.1.1 p.1.2 p.2) H OB := by
  let ls := head_affine_lines_poly.comp (fst S Vs)
  let cover := parallel_cover_check_poly.comp (ls.prod (snd S Vs))
  let env := fst (encPair H V) N
  let radius := snd (encPair H V) N
  let p := env.fst'
  let a := env.snd'.fst'
  let each := thick_bad_parallel_graph_at_poly.comp (((p.fst'.prod a).prod radius).prod p.snd')
  let radii := thick_graph_radii_poly.comp (fst H V).fst'.fst'
  have inner : ComputableInPolyTime (fun p : ((Ramps×Int)×List JointPoint)×AffineValue=>
    (thickGraphRadii p.1.1.1).map (fun radius=>thickBadParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 radius p.1.2))
      (encPair H V) Obs := mapWithInput (f := fun (p : ((Ramps×Int)×List JointPoint)×AffineValue) radius=>
        thickBadParallelGraphAt p.1.1.1 p.1.1.2 p.2.1 radius p.1.2) radii each
  let mapped := mapWithInput (f := fun (p : (Ramps×Int)×List JointPoint) (l : AffineValue)=>
    (thickGraphRadii p.1.1).map fun radius=>thickBadParallelGraphAt p.1.1 p.1.2 l.1 radius p.2) ls inner
  let search := first_head_decision_poly.comp ((flatten OB).comp mapped)
  exact (cover.ite search (const (encOut:=OB) (some false))).of_enc_eq
    (fun p=>by simp [thickBadHeadGraphSearch,List.flatMap_def])

theorem thick_bad_head_check_poly :
    ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>thickBadHeadCheck p.1.1 p.1.2 p.2)
      (encPair (encPair R D) Ds) OB := by
  let p := fst (encPair R D) Ds
  have args : ComputableInPolyTime (fun p : (Ramps×(Nat×Int))×Charges=>
    ((p.1.1,p.1.2.2),jointHeadVectors p.1.1 p.1.2 p.2)) (encPair (encPair R D) Ds) H :=
    (p.fst'.prod p.snd'.snd').prod joint_head_vectors_poly
  exact (thick_bad_head_graph_poly.comp args).of_enc_eq (fun p=>rfl)

#print axioms thick_bad_ranges_poly
#print axioms thick_bad_table_poly
#print axioms thick_bad_head_check_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
