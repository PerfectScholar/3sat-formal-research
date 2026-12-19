import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearn

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Direction (TallyRow encVector encTallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn labels_poly)
open CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors
open scoped Cslib.Complexity.XORSAT.Dense
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev T := encTallyRow
private abbrev M := encList N
private abbrev Ms := encList M
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev St := encPair N XORSAT.Dense.encRow
private abbrev Sts := encList St
private abbrev R := encPair N M
private abbrev Rs := encList R
private abbrev X := encPair U (encPair T G)
private abbrev O := encOption M

theorem equation_poly : ComputableInPolyTime equation M E :=
  encAffineEquation_mk_polyTime N id' (const false)

theorem display_poly : ComputableInPolyTime (fun p : TallyRow×Equations=>display p.1 p.2) (encPair T G) G := by
  let names := TallyProject.names_poly.comp (fst T G).fst'
  let unit := cons' (id' (encIn:=N)) (cons' id' (const (encOut:=M) []))
  exact listAppend' (snd T G) ((map (equation_poly.comp unit)).comp names)

theorem reads_poly : ComputableInPolyTime reads G Rs := by
  let stage := labels_poly.prod SignedAffineStamps.analyze_poly.snd'
  let ctx := fst (encPair M Sts) St
  let st := snd (encPair M Sts) St
  have coeff : ComputableInPolyTime (fun r : XORSAT.Dense.Row=>r.coeffs) XORSAT.Dense.encRow encBits := by fun_prop
  let support := Readout.support_poly.comp (ctx.fst'.prod (coeff.comp st.snd'))
  let out := mapWithInput (f:=fun (p : Mask×SignedAffineStamps.Stamps) e=>(e.1,Readout.support p.1 e.2.coeffs))
    (snd M Sts) (st.fst'.prod support)
  exact out.comp stage

theorem column_poly : ComputableInPolyTime (fun p : Readouts×Nat=>column p.1 p.2) (encPair Rs N) M := by
  let ctx := fst (encPair Rs N) R
  let row := snd (encPair Rs N) R
  let keep := filterWithInput (test:=fun (p : Readouts×Nat) e=>e.2.contains p.2)
    (fst Rs N) (contains row.snd' ctx.snd')
  exact (map (fst N M)).comp keep

attribute [local irreducible] reads column in
theorem generators_poly : ComputableInPolyTime generators G Ms := by
  let stage := labels_poly.prod reads_poly
  let p := fst (encPair M Rs) N
  let code := column_poly.comp (p.snd'.prod (snd (encPair M Rs) N))
  exact (mapWithInput (f:=fun (p : Mask×Readouts) x=>column p.2 x) (fst M Rs) code).comp stage

attribute [local irreducible] generators display splitCheck in
theorem bad_mask_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Equations=>badMask p.1 p.2.1 p.2.2) X O := by
  let ctx := fst X M
  let data := generators_poly.comp (display_poly.comp (snd U (encPair T G)))
  let test := split_check_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd X M)))
  exact findWithInput (test:=fun (p : Nat×TallyRow×Equations) m=> !splitCheck p.1 p.2.1 m) data (bool_not.comp test)

attribute [local irreducible] badMask Frequency.separate in
theorem offer_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Equations=>offer p.1 p.2.1 p.2.2) X O := by
  let ctx := fst X M
  let next := Frequency.separate_poly.comp (ctx.fst'.prod (ctx.snd'.fst'.prod (snd X M)))
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow×Equations) m=>Frequency.separate p.1 p.2.1 m)
    bad_mask_poly (const (encOut:=O) none) next).of_enc_eq
  intro p
  cases h : badMask p.1 p.2.1 p.2.2 <;> simp [offer,h]

attribute [local irreducible] offer in
theorem step_poly : ComputableInPolyTime (fun p : Nat×TallyRow×Equations=>step p.1 p.2.1 p.2.2) X G := by
  let old := (snd U (encPair T G)).snd'
  let add := cons' (equation_poly.comp (snd X M)) (fst X M).snd'.snd'
  apply (optionElimWithInput (body:=fun (p : Nat×TallyRow×Equations) f=>equation f::p.2.2) offer_poly old add).of_enc_eq
  intro p
  cases h : offer p.1 p.2.1 p.2.2 <;> simp [step,h]

#print axioms generators_poly
#print axioms bad_mask_poly
#print axioms offer_poly
#print axioms step_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.Learn

