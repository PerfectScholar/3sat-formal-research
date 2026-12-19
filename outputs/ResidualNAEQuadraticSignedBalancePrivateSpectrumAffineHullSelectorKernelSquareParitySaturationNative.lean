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

attribute [local irreducible] chooseKey in
theorem bindings_poly : ComputableInPolyTime (fun p : Equations×List Nat=>bindings p.1 p.2) H Bt :=
  mapWithInput (f:=fun (p : Equations×List Nat) x=>(x,chooseKey p.1 p.2 x))
    (snd G Ns) ((snd H N).prod choose_key_poly)

theorem cached_binary_poly : ComputableInPolyTime (fun p : BindingTable×Nat=>cached p.1 p.2) (encPair Bt N) D := by
  let ctx := fst (encPair Bt N) F
  let item := snd (encPair Bt N) F
  let found := findWithInput (test:=fun (p : BindingTable×Nat) e=>e.1==p.2)
    (fst Bt N) (beq item.fst' ctx.snd')
  apply (optionElimWithInput (body:=fun (_ : BindingTable×Nat) e=>e.2) found
    (const (encOut:=D) (0,false)) ((snd (encPair Bt N) F).snd')).of_enc_eq
  intro p
  cases h : p.1.find? (fun e=>e.1==p.2) <;> simp [cached,h]

attribute [local irreducible] cached in
theorem moved_binary_poly : ComputableInPolyTime (fun p : BindingTable×Weight=>movedCached p.1 p.2) (encPair Bt W) W := by
  let bind := cached_binary_poly.comp ((fst Bt W).prod (snd Bt W).fst')
  let stage := bind.prod (snd Bt W).snd'
  let p := fst D I
  let w := snd D I
  exact ((p.fst'.prod (p.snd'.ite (intBin_neg.comp w) w)).comp stage)

attribute [local irreducible] bindings movedCached Kernel.canonical in
theorem quotient_prepared_poly : ComputableInPolyTime (fun p : Equations×System=>quotientPrepared p.1 p.2) (encPair G Vs) Vs := by
  let stage := (bindings_poly.comp ((fst G Vs).prod (names_poly.comp (snd G Vs)))).prod (snd G Vs)
  let v := snd (encPair Bt Vs) V
  let w := snd (encPair (encPair Bt Vs) V) W
  let bank := (fst (encPair (encPair Bt Vs) V) W).fst'.fst'
  have row : ComputableInPolyTime (fun p : (BindingTable×System)×Vector=>p.2.map (movedCached p.1.1))
      (encPair (encPair Bt Vs) V) V :=
    mapWithInput (f:=fun (p : (BindingTable×System)×Vector) w=>movedCached p.1.1 w)
    v (moved_binary_poly.comp (bank.prod w))
  have canonicalRow : ComputableInPolyTime (fun p : (BindingTable×System)×Vector=>Kernel.canonical (p.2.map (movedCached p.1.1)))
      (encPair (encPair Bt Vs) V) V := Kernel.canonical_poly.comp row
  let rows := mapWithInput (f:=fun (p : BindingTable×System) v=>Kernel.canonical (v.map (movedCached p.1)))
    (snd Bt Vs) canonicalRow
  exact rows.comp stage

attribute [local irreducible] quotientPrepared liftSystem in
theorem quotient_poly : ComputableInPolyTime (fun p : System×Equations=>quotient p.1 p.2) (encPair Vs G) Vs :=
  quotient_prepared_poly.comp ((snd Vs G).prod (lift_poly.comp (fst Vs G)))

#print axioms compare_poly
#print axioms choose_key_poly
#print axioms bindings_poly
#print axioms cached_binary_poly
#print axioms quotient_prepared_poly
#print axioms quotient_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Saturation




