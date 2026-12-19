import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullQuotient

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector)
open Direction (TallyRow encVector encTallyRow)
open Period (Mask)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open CanonicalResidual.PhaseJoin.GuardedParityPath.Cut.Streams.Delayed.Factored.Syndrome
open Periods (linear)
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Bs := encList B
private abbrev Bss := encList Bs
private abbrev M := encList N
private abbrev Ms := encList M
private abbrev T := encTallyRow
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev D := encList G
private abbrev O := encOption D
private abbrev Y := encPair T (encPair G G)
private abbrev A := encPair U (encPair T M)
private abbrev Z := encPair U T
private abbrev K := encPair G O

theorem masks_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>masks p.1 p.2.1 p.2.2) A Ms := by
  let display := Period.Learn.display_poly.comp ((snd U (encPair T M)).fst'.prod close_poly)
  exact Period.Learn.generators_poly.comp display

attribute [local irreducible] masks in
theorem raw_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>raw p.1 p.2.1 p.2.2) A G := by
  let ctx := (fst A M).snd'.fst'
  let row := visible_poly.comp (ctx.prod (snd A M))
  exact mapWithInput (f:=fun (p : Nat×TallyRow×Mask) m=>Period.Learn.equation (visible p.2.1 m)) masks_poly
    (Period.Learn.equation_poly.comp row)

theorem hull_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>hull p.1 p.2.1 p.2.2) A G :=
  AffineRelativeBasis.select_poly.comp ((const (encOut:=G) []).prod raw_poly)

theorem signed_poly : ComputableInPolyTime (fun p : Equations×Mask=>signed p.1 p.2) (encPair G M) G := by
  let ctx := fst (encPair G M) E
  let vars := encAffineEquation_vars_polyTime N (snd (encPair G M) E)
  let rhs := linear_poly.comp (vars.prod ctx.snd')
  exact mapWithInput (f:=fun (p : Equations×Mask) (e : Eqn)=>(⟨e.vars,linear e.vars p.2.contains⟩ : Eqn))
    (fst G M) (encAffineEquation_mk_polyTime N vars rhs)

attribute [local irreducible] raw Period.Learn.close AffineRelativeBasis.select in
theorem remainder_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>remainder p.1 p.2.1 p.2.2) A G := by
  unfold remainder
  exact AffineRelativeBasis.select_poly.comp (raw_poly.prod (Period.Learn.close_poly.comp ((fst U (encPair T M)).prod (snd U (encPair T M)).fst')))

attribute [local irreducible] raw Period.Learn.close AffineRelativeBasis.select signed in
theorem plan_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Mask=>
    (signed (hull p.1 p.2.1 p.2.2) p.2.2,remainder p.1 p.2.1 p.2.2)) A (encPair G G) := by
  unfold hull remainder
  let p := snd U (encPair T M)
  let stage := raw_poly.prod (p.snd'.prod (Period.Learn.close_poly.comp ((fst U (encPair T M)).prod p.fst')))
  let info := snd G (encPair M G)
  let base := AffineRelativeBasis.select_poly.comp ((const (encOut:=G) []).prod (fst G (encPair M G)))
  let signedBoard := signed_poly.comp (base.prod info.fst')
  let remain := AffineRelativeBasis.select_poly.comp ((fst G (encPair M G)).prod info.snd')
  exact (signedBoard.prod remain).comp stage

theorem permitted_poly : ComputableInPolyTime (fun p : TallyRow×Equations×Equations×List Bool=>permitted p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encPair T (encPair G (encPair G Bs))) B := by
  let p := snd T (encPair G (encPair G Bs))
  let board := listAppend' p.fst' (Period.QuotientRow.with_bits_poly.comp p.snd')
  let mask := Period.QuotientRow.zero_model_poly.comp board
  let r := fst T (encPair G (encPair G Bs))
  let read := Period.QuotientRow.read_mask_poly.comp (mask.prod r.fst')
  exact contains r.snd' read

attribute [local irreducible] permitted Period.QuotientRow.words in
theorem denials_poly (k : Nat) : ComputableInPolyTime (fun p : TallyRow×Equations×Equations=>denials k p.1 p.2.1 p.2.2) Y D := by
  let p := fst Y Bs
  let bs := snd Y Bs
  let test := permitted_poly.comp (p.fst'.prod (p.snd'.fst'.prod (p.snd'.snd'.prod bs)))
  let denied := filterWithInput (test:=fun (p : TallyRow×Equations×Equations) bs=> !permitted p.1 p.2.1 p.2.2 bs)
    ((Period.QuotientRow.words_poly k).comp (snd T (encPair G G)).snd') (bool_not.comp test)
  exact mapWithInput (f:=fun (p : TallyRow×Equations×Equations) bs=>Period.QuotientRow.withBits p.2.2 bs) denied
    (Period.QuotientRow.with_bits_poly.comp (p.snd'.snd'.prod bs))

attribute [local irreducible] denials hull remainder signed in
theorem packet_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyRow=>packet k p.1 p.2) Z K := by
  let ctx := fst Z M
  let stage := ctx.snd'.prod (plan_poly.comp (ctx.fst'.prod (ctx.snd'.prod (snd Z M))))
  let plan := snd T (encPair G G)
  let gate := unary_le' ((length_list E).comp plan.snd') (const k)
  let data := ((optionSome D).comp (denials_poly k))
  let good := plan.fst'.prod (gate.ite data (const (encOut:=O) none))
  let next := good.comp stage
  let empty := const (encIn:=Z) (encOut:=K) ([⟨[],true⟩],some [])
  have next' : ComputableInPolyTime (fun (p : (Nat×TallyRow)×Mask)=>
    let h := signed (hull p.1.1 p.1.2 p.2) p.2
    let q := remainder p.1.1 p.1.2 p.2
    (h,if q.length≤k then some (denials k p.1.2 h q) else none)) (encPair Z M) K := by
    apply next.of_enc_eq
    intro p
    by_cases fit : (remainder p.1.1 p.1.2 p.2).length≤k <;> simp [Function.comp_apply,fit]
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow) anchor=>
    let h := signed (hull p.1 p.2 anchor) anchor
    let q := remainder p.1 p.2 anchor
    (h,if q.length≤k then some (denials k p.2 h q) else none)) initial_poly empty next').of_enc_eq
  intro p
  cases h : initial p.1 p.2 <;> simp [packet,h]

#print axioms raw_poly
#print axioms signed_poly
#print axioms plan_poly
#print axioms denials_poly
#print axioms packet_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull
