import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberRangeQuery
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitJointArmThickFiberGraphNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective

open Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3500000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev OB := encOption B
private abbrev V := encPair I I
private abbrev Vs := encList V
private abbrev Q := encPair Vs V
private abbrev A := encPair (encPair N Vs) V
private abbrev F := encPair (encPair N V) V

theorem unit_interval_hit_poly :
    ComputableInPolyTime (fun p : List FieldInterval×(Int×Int)=>unitIntervalHit p.1 p.2.1 p.2.2) Q B := by
  let args := (fst Q V).snd'
  let row := snd Q V
  exact (anyWithInput (test := fun (p : List FieldInterval×(Int×Int)) q =>
      decide (q.1≤p.2.2) && decide (p.2.1<q.2))
    (fst Vs V) (bool_and' (intBin_le' row.fst' args.snd') (intBin_lt' args.fst' row.snd'))).of_enc_eq
      (fun p=>by simp [unitIntervalHit])

theorem eroded_anchor_hit_poly :
    ComputableInPolyTime (fun p : (Nat×FieldInterval)×(Int×Int)=>erodedAnchorHit p.1.1 p.1.2 p.2.1 p.2.2) F B := by
  let r := eroded_range_poly.comp (fst (encPair N V) V)
  let args := snd (encPair N V) V
  let left := bool_and' (intBin_le' args.fst' r.fst') (intBin_le' r.fst' args.snd')
  let right := bool_and' (intBin_le' args.fst' r.snd') (intBin_le' r.snd' args.snd')
  exact (bool_or' left right).of_enc_eq (fun p=>by simp [erodedAnchorHit])

theorem eroded_range_hit_poly :
    ComputableInPolyTime (fun p : (Nat×FieldInterval)×(Int×Int)=>erodedRangeHit p.1.1 p.1.2 p.2.1 p.2.2) F B := by
  let r := eroded_range_poly.comp (fst (encPair N V) V)
  let args := snd (encPair N V) V
  exact (bool_and' (intBin_le' r.fst' args.snd') (intBin_le' args.fst' r.snd')).of_enc_eq
    (fun p=>by simp [erodedRangeHit])

theorem thick_fiber_range_query_poly :
    ComputableInPolyTime (fun p : (Nat×List FieldInterval)×(Int×Int)=>thickFiberRangeQuery p.1.1 p.1.2 p.2.1 p.2.2) A OB := by
  let env := fst A V
  let row := snd A V
  let radius := intBin_natCast.comp (fst (encPair N Vs) V).fst'
  let bounds := snd (encPair N Vs) V
  let ps := (fst (encPair N Vs) V).snd'
  let anchor := anyWithInput (test := fun (p : (Nat×List FieldInterval)×(Int×Int)) q=>
      erodedAnchorHit p.1.1 q p.2.1 p.2.2) ps
    (eroded_anchor_hit_poly.comp (((env.fst'.fst').prod row).prod env.snd'))
  let overlap := anyWithInput (test := fun (p : (Nat×List FieldInterval)×(Int×Int)) q=>
      erodedRangeHit p.1.1 q p.2.1 p.2.2) ps
    (eroded_range_hit_poly.comp (((env.fst'.fst').prod row).prod env.snd'))
  let lo := bounds.fst'
  let hi := bounds.snd'
  let empty := intBin_lt' hi lo
  let twice := intBin_add' radius radius
  let wide := intBin_le' (intBin_add' lo twice) hi
  let go := unit_interval_hit_poly.comp (ps.prod ((intBin_add' lo radius).prod (intBin_sub' hi radius)))
  exact (empty.ite (const (encOut:=OB) (some false))
      (anchor.ite (const (encOut:=OB) (some true))
        ((bool_not.comp overlap).ite (const (encOut:=OB) (some false))
          (wide.ite ((optionSome B).comp go) (const none))))).of_enc_eq (fun p=>by
      simp [thickFiberRangeQuery,two_mul])

theorem thick_fiber_range_query_unknown (radius : Nat) (ps : List FieldInterval) (lo hi : Int)
    (h : thickFiberRangeQuery radius ps lo hi=none) :
    lo≤hi ∧ ps.any (fun p=>erodedAnchorHit radius p lo hi)=false ∧
    ps.any (fun p=>erodedRangeHit radius p lo hi)=true ∧ hi<lo+2*(radius:Int) := by
  by_cases empty : hi<lo
  · simp [thickFiberRangeQuery,empty] at h
  · by_cases anchor : ps.any (fun p=>erodedAnchorHit radius p lo hi)=true
    · simp [thickFiberRangeQuery,empty,anchor] at h
    · by_cases overlaps : ps.any (fun p=>erodedRangeHit radius p lo hi)=true
      · by_cases wide : lo+2*(radius:Int)≤hi
        · simp [thickFiberRangeQuery,empty,anchor,overlaps,wide] at h
        · exact ⟨by omega,Bool.eq_false_iff.mpr anchor,overlaps,by omega⟩
      · simp [thickFiberRangeQuery,empty,anchor,overlaps] at h

theorem thick_range_narrow_control :
    thickFiberRangeQuery 1 [(-1,4)] 1 1=none ∧
    thickFiberRangeQuery 1 [(-1,4)] 0 2=some true ∧
    thickFiberRangeQuery 1 [(-1,4)] 4 4=some false := by decide

#print axioms unit_interval_hit_poly
#print axioms thick_fiber_range_query_poly
#print axioms thick_fiber_range_query_unknown
#print axioms thick_range_narrow_control

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.JointArmObjective
