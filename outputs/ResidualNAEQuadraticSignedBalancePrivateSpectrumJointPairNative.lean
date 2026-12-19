import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointPair
import ResidualNAEQuadraticSignedBalancePrivateSpectrumJointReachAlignNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumBundleNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow encVector encTallyRow)
set_option maxHeartbeats 1600000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev Ns := encList N
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev T := encTallyRow
private abbrev AxisEnc := encPair V I
private abbrev R := encPair AxisEnc (encPair V Is)
abbrev encData := encPair V (encPair R R)
private abbrev D := encData
private abbrev P := JointReach.encPoint
private abbrev Ps := JointReach.encPoints
private abbrev Source := encPair Ns (encPair T T)
private abbrev OD := encOption D
private abbrev OT := encOption T
private abbrev A := encPair R (encPair R (encPair I P))
private abbrev Base := encPair R (encPair R (encPair Ps I))
private abbrev Q := encPair U D

theorem report_poly : ComputableInPolyTime (fun z : List Nat×TallyRow=>report z.1 z.2) (encPair Ns T) R := by
  let outside := fst Ns T
  let r := snd Ns T
  let args := outside.prod r.fst'
  exact (Bundle.axis_poly.comp (TallyProject.public_poly.comp args)).prod
    ((TallyProject.hidden_poly.comp args).prod r.snd')

theorem combine_key_poly : ComputableInPolyTime (fun z : Report×Report=>combineKey z.1 z.2) (encPair R R) V := by
  let a := (fst R R).fst'.fst'
  let b := (snd R R).fst'.fst'
  exact Bundle.choose_key_poly.comp (cons' a (cons' b (const (encOut:=Vs) [])))

theorem compile_poly : ComputableInPolyTime (fun z : List Nat×TallyRow×TallyRow=>compile z.1 z.2.1 z.2.2) Source OD := by
  let ns := fst Ns (encPair T T)
  let rr := snd Ns (encPair T T)
  let reports := (report_poly.comp (ns.prod rr.fst')).prod (report_poly.comp (ns.prod rr.snd'))
  let prepared := combine_key_poly.prod (id' (encIn:=encPair R R))
  let k := fst V (encPair R R)
  let r := (snd V (encPair R R)).fst'
  let q := (snd V (encPair R R)).snd'
  let ok := bool_and' (Bundle.compatible_poly.comp (k.prod r.fst')) (Bundle.compatible_poly.comp (k.prod q.fst'))
  exact (ok.ite (optionSome D) (const none)).comp (prepared.comp reports)

theorem accepts_poly : ComputableInPolyTime (fun z : Report×Report×Int×JointReach.Point=>accepts z.1 z.2.1 z.2.2.1 z.2.2.2) A B := by
  let r := fst R (encPair R (encPair I P))
  let q := (snd R (encPair R (encPair I P))).fst'
  let t := (snd R (encPair R (encPair I P))).snd'.fst'
  let h := (snd R (encPair R (encPair I P))).snd'.snd'
  let a := intBin_add' (intBin_mul' r.fst'.snd' t) h.fst'
  let b := intBin_add' (intBin_mul' q.fst'.snd' t) h.snd'
  exact bool_and' (contains r.snd'.snd' a) (contains q.snd'.snd' b)

attribute [local irreducible] accepts in
theorem permits_poly : ComputableInPolyTime (fun z : Report×Report×List JointReach.Point×Int=>permits z.1 z.2.1 z.2.2.1 z.2.2.2) Base B := by
  let src := fst Base P
  let args := src.fst'.prod (src.snd'.fst'.prod (src.snd'.snd'.snd'.prod (snd Base P)))
  exact anyWithInput (test:=fun (z : Report×Report×List JointReach.Point×Int) h=>accepts z.1 z.2.1 z.2.2.2 h)
    (snd R (encPair R (encPair Ps I))).snd'.fst' (accepts_poly.comp args)

theorem project_poly : ComputableInPolyTime (fun z : Nat×Data=>project z.1 z.2) Q T := by
  let cap := fst U D
  let d := snd U D
  let r := d.snd'.fst'
  let q := d.snd'.snd'
  let reach := JointReach.aligned_reach_poly.comp (cap.prod (r.snd'.fst'.prod q.snd'.fst'))
  let candidates := TallyProject.box_poly.comp cap
  let stage := r.prod (q.prod (reach.prod candidates))
  let F := encPair R (encPair R (encPair Ps Is))
  let ctx := fst F I
  let test := permits_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (ctx.snd'.snd'.fst'.prod (snd F I))))
  let out := filterWithInput (test:=fun (q : Report×Report×List JointReach.Point×List Int) t=>permits q.1 q.2.1 q.2.2.1 t)
    (snd R (encPair R (encPair Ps Is))).snd'.snd' test
  exact d.fst'.prod (out.comp stage)

theorem reduce_poly : ComputableInPolyTime (fun z : Nat×List Nat×TallyRow×TallyRow=>reduce z.1 z.2.1 z.2.2.1 z.2.2.2)
    (encPair U Source) OT :=
  optionMapWithInput (f:=fun (z : Nat×List Nat×TallyRow×TallyRow) d=>project z.1 d)
    (compile_poly.comp (snd U Source)) (project_poly.comp ((fst (encPair U Source) D).fst'.prod (snd (encPair U Source) D)))

#print axioms compile_poly
#print axioms project_poly
#print axioms reduce_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointPair
