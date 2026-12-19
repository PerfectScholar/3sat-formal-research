import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParitySaturation

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Direction (encVector)
open Gram (Vector Weight)
set_option maxHeartbeats 1000000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev O := encOption B
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev W := encPair N I
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev P := encPair N N
private abbrev D := encPair N B
private abbrev F := encPair N D
private abbrev Bt := encList F
private abbrev Q := encPair G P
private abbrev H := encPair G Ns
private abbrev X := encPair H N

theorem test_poly : ComputableInPolyTime (fun p : (Nat×Nat)×Bool=>testEquation p.1.1 p.1.2 p.2) (encPair P B) E :=
  encAffineEquation_mk_polyTime N
    (listAppend' (mask_poly.comp (fst P B).fst') (mask_poly.comp (fst P B).snd')) (snd P B)

attribute [local irreducible] testEquation AffineWidthTwo.implies in
theorem compare_poly : ComputableInPolyTime (fun p : Equations×(Nat×Nat)=>compare p.1 p.2.1 p.2.2) Q O := by
  let g := fst G P
  let p := snd G P
  let left := AffineWidthTwo.implies_poly.comp (g.prod (test_poly.comp (p.prod (const false))))
  let right := AffineWidthTwo.implies_poly.comp (g.prod (test_poly.comp (p.prod (const true))))
  exact left.ite (const (some false)) (right.ite (const (some true)) (const none))

attribute [local irreducible] compare in
theorem choose_key_poly : ComputableInPolyTime (fun p : (Equations×List Nat)×Nat=>chooseKey p.1.1 p.1.2 p.2) X D := by
  let ctx := fst X N
  let x := ctx.snd'
  let y := snd X N
  let report := compare_poly.comp (ctx.fst'.fst'.prod (x.prod y))
  let found := findWithInput (test:=fun (c : (Equations×List Nat)×Nat) y=>(compare c.1.1 c.2 y).isSome)
    (fst H N).snd' (optionIsSome report)
  let chosen := optionGetDWithInput found (snd H N)
  let stage := (id' (encIn:=X)).prod chosen
  let bit := optionGetDWithInput report (const (encOut:=B) false)
  exact ((snd X N).prod bit).comp stage

#print axioms choose_key_poly
