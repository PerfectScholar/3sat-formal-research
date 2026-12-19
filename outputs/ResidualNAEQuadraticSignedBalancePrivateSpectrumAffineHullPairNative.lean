import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullPair

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow encVector encTallyRow)
open CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.JointReach (Column Columns Point)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev T := encTallyRow
private abbrev V := encVector
private abbrev P := JointReach.encPoint
private abbrev C := JointReach.encColumn
private abbrev Cs := JointReach.encColumns
private abbrev X := encPair U (encPair T T)
private abbrev A := encPair U (encPair Is Is)

theorem radix_poly : ComputableInPolyTime radix U U := unary_add' id' (const 1)

theorem budget_poly : ComputableInPolyTime budget U U := unary_add' id' (unary_mul' radix_poly id')

theorem code_poly : ComputableInPolyTime (fun p : Nat×Point=>code p.1 p.2) (encPair U P) I := by
  let cap := intBin_natCast.comp (unary_to_binary.comp (radix_poly.comp (fst U P)))
  let p := snd U P
  exact intBin_add' p.fst' (intBin_mul' cap p.snd')

theorem flatten_poly : ComputableInPolyTime (fun p : Nat×Columns=>flatten p.1 p.2) (encPair U Cs) V := by
  let ctx := fst (encPair U Cs) C
  let c := snd (encPair U Cs) C
  exact mapWithInput (f:=fun (p : Nat×Columns) (c : Column)=>(c.1,code p.1 c.2)) (snd U Cs)
    (c.fst'.prod (code_poly.comp (ctx.fst'.prod c.snd')))

attribute [local irreducible] flatten JointReach.align in
theorem vector_poly : ComputableInPolyTime (fun p : Nat×TallyRow×TallyRow=>vector p.1 p.2.1 p.2.2) X V := by
  let rows := snd U (encPair T T)
  let aligned := JointReach.align_poly.comp (rows.fst'.fst'.prod rows.snd'.fst')
  exact flatten_poly.comp ((fst U (encPair T T)).prod aligned)

attribute [local irreducible] TallyProject.reachable in
theorem allowed_poly : ComputableInPolyTime (fun p : Nat×TallyRow=>allowed p.1 p.2) (encPair U T) Is := by
  let data := TallyProject.reachable_poly.comp ((fst U T).prod (snd U T).fst')
  let ctx := fst (encPair U T) I
  exact filterWithInput (test:=fun (p : Nat×TallyRow) z=>p.2.2.contains z) data
    (contains ctx.snd'.snd' (snd (encPair U T) I))

attribute [local irreducible] allowed code in
theorem domain_poly : ComputableInPolyTime (fun p : Nat×TallyRow×TallyRow=>domain p.1 p.2.1 p.2.2) X Is := by
  let cap := fst U (encPair T T)
  let rows := snd U (encPair T T)
  let stage := cap.prod ((allowed_poly.comp (cap.prod rows.fst')).prod (allowed_poly.comp (cap.prod rows.snd')))
  let ctx := fst A I
  let vctx := fst (encPair A I) I
  let y := snd (encPair A I) I
  let code := code_poly.comp (vctx.fst'.fst'.prod (vctx.snd'.prod y))
  let row := mapWithInput (f:=fun (p : (Nat×List Int×List Int)×Int) y=>Pair.code p.1.1 (p.2,y))
    (ctx.snd'.snd') code
  let run := flatMapWithInput (encB:=I) (f:=fun (p : Nat×List Int×List Int) x=>p.2.2.map fun y=>Pair.code p.1 (x,y))
    (snd U (encPair Is Is)).fst' row
  exact run.comp stage

theorem pack_poly : ComputableInPolyTime (fun p : Nat×TallyRow×TallyRow=>pack p.1 p.2.1 p.2.2) X T :=
  vector_poly.prod domain_poly

#print axioms budget_poly
#print axioms vector_poly
#print axioms allowed_poly
#print axioms domain_poly
#print axioms pack_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Pair
