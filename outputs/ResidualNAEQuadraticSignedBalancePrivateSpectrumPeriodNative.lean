import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriod

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow encVector encTallyRow)
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev V := encVector
private abbrev W := encPair N I
private abbrev T := encTallyRow
private abbrev M := encList N
private abbrev Ms := encList M
private abbrev Pt := JointReach.encPoint
private abbrev Pts := JointReach.encPoints
private abbrev X := encPair U (encPair T M)

theorem flip_weight_poly : ComputableInPolyTime (fun p : Mask×Weight=>flipWeight p.1 p.2) (encPair M W) W := by
  let row := snd M W
  let sign := contains (fst M W) row.fst'
  exact row.fst'.prod (sign.ite (intBin_neg.comp row.snd') row.snd')

theorem flip_vector_poly : ComputableInPolyTime (fun p : Mask×Vector=>flipVector p.1 p.2) (encPair M V) V :=
  mapWithInput (f:=fun (p : Mask×Vector) w=>flipWeight p.1 w) (snd M V)
    (flip_weight_poly.comp ((fst (encPair M V) W).fst'.prod (snd (encPair M V) W)))

attribute [local irreducible] flipVector in
theorem check_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>check p.1 p.2.1 p.2.2) X B := by
  let row := (snd U (encPair T M)).fst'
  let m := (snd U (encPair T M)).snd'
  let v := row.fst'
  let w := flip_vector_poly.comp (m.prod v)
  let points := JointReach.aligned_reach_poly.comp ((fst U (encPair T M)).prod (v.prod w))
  let src := (fst X Pt).snd'.fst'.snd'
  let z := snd X Pt
  exact allWithInput (test:=fun (q : Nat×TallyRow×Mask) z=>q.2.1.2.contains z.1==q.2.1.2.contains z.2)
    points (beq (contains src z.fst') (contains src z.snd'))

theorem split_points_poly : ComputableInPolyTime (fun p : Nat×Vector×Mask=>splitPoints p.1 p.2.1 p.2.2)
    (encPair U (encPair V M)) Pts := by
  let arg := snd U (encPair V M)
  let a := arg.snd'.prod arg.fst'
  let cap := fst U (encPair V M)
  let xs := TallyProject.reachable_poly.comp (cap.prod (TallyProject.public_poly.comp a))
  let ys := TallyProject.reachable_poly.comp (cap.prod (TallyProject.hidden_poly.comp a))
  let Q := encPair Is Is
  let P := encPair Q I
  let line := mapWithInput (f:=fun (p : (List Int×List Int)×Int) y=>(p.2,y))
    (fst Q I).snd' ((fst P I).snd'.prod (snd P I))
  let cross := flatMapWithInput (f:=fun (p : List Int×List Int) x=>p.2.map fun y=>(x,y)) (fst Is Is) line
  exact cross.comp (xs.prod ys)

theorem split_check_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>splitCheck p.1 p.2.1 p.2.2) X B := by
  let row := (snd U (encPair T M)).fst'
  let m := (snd U (encPair T M)).snd'
  let points := split_points_poly.comp ((fst U (encPair T M)).prod (row.fst'.prod m))
  let ds := (fst X Pt).snd'.fst'.snd'
  let p := snd X Pt
  let a := contains ds (intBin_add' p.fst' p.snd')
  let b := contains ds (intBin_sub' p.snd' p.fst')
  have eq : ComputableInPolyTime (fun q : (Nat×TallyRow×Mask)×JointReach.Point=>
      q.1.2.1.2.contains (q.2.1+q.2.2)==q.1.2.1.2.contains (-q.2.1+q.2.2)) (encPair X Pt) B := by
    exact (beq a b).of_enc_eq (fun _=>by simp [sub_eq_add_neg,add_comm])
  exact allWithInput points eq

theorem local_candidates_poly : ComputableInPolyTime localCandidates T Ms := by
  have names : ComputableInPolyTime (fun r : TallyRow=>TallyProject.names r.1) T M :=
    (map (fst N I)).comp (fst V (encList I))
  let single := (map (cons' (id' (encIn:=N)) (const (encOut:=M) []))).comp names
  let two := cons' (fst N N) (cons' (snd N N) (const (encOut:=M) []))
  let pairs := (map two).comp ((CliqueBalance.pairs_poly N).comp names)
  exact listAppend' (listAppend' single pairs) (cons' names (const []))

attribute [local irreducible] splitCheck localCandidates in
theorem local_periods_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>localPeriods p.1 p.2) (encPair U T) Ms :=
  filterWithInput (test:=fun (p : Nat×TallyRow) m=>splitCheck p.1 p.2 m)
    (local_candidates_poly.comp (snd U T))
    (split_check_poly.comp ((fst (encPair U T) M).fst'.prod ((fst (encPair U T) M).snd'.prod (snd (encPair U T) M))))

#print axioms flip_vector_poly
#print axioms check_poly
#print axioms split_points_poly
#print axioms split_check_poly
#print axioms local_candidates_poly
#print axioms local_periods_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period

