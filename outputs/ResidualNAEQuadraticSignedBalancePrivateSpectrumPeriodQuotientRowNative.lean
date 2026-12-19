import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodQuotientRow
import ResidualNAEQuadraticSignedBalancePrivateSpectrumPeriodLearnClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Direction (TallyRow encVector encTallyRow)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open scoped Cslib.Complexity.XORSAT.Dense
set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev Bs := encList B
private abbrev Bss := encList Bs
private abbrev M := encList N
private abbrev V := encVector
private abbrev W := encPair N I
private abbrev T := encTallyRow
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev D := encList G
private abbrev St := encPair N XORSAT.Dense.encRow
private abbrev Sts := encList St
private abbrev A := encPair T G
private abbrev X := encPair U T
private abbrev O := encOption D

theorem with_bits_poly : ComputableInPolyTime (fun p : Equations×List Bool=>withBits p.1 p.2) (encPair G Bs) G := by
  let arg := encPair E B
  have vars : ComputableInPolyTime (fun e : Eqn=>e.vars) E M := by fun_prop
  let entry := encAffineEquation_mk_polyTime N (vars.comp (fst E B)) (snd E B)
  exact (map entry).comp (zip E B)

theorem zero_model_poly : ComputableInPolyTime zeroModel G M := by
  have rhs : ComputableInPolyTime (fun r : XORSAT.Dense.Row=>r.rhs) XORSAT.Dense.encRow B := by fun_prop
  let live := (filter (rhs.comp (snd N XORSAT.Dense.encRow))).comp SignedAffineStamps.analyze_poly.snd'
  exact (map (fst N XORSAT.Dense.encRow)).comp live

theorem representative_poly : ComputableInPolyTime (fun p : Equations×List Bool=>representative p.1 p.2) (encPair G Bs) M :=
  zero_model_poly.comp with_bits_poly

theorem read_mask_poly : ComputableInPolyTime (fun p : Mask×Vector=>Gram.read p.1.contains p.2) (encPair M V) I := by
  let ctx := fst (encPair M V) W
  let row := snd (encPair M V) W
  have entry : ComputableInPolyTime (fun p : (Mask×Vector)×Weight=>Gram.entryValue p.1.1.contains p.2)
      (encPair (encPair M V) W) I := by
    exact ((contains ctx.fst' row.fst').ite row.snd' (intBin_neg.comp row.snd')).of_enc_eq (fun q=>by
      rcases q with ⟨⟨m,v⟩,p⟩
      by_cases h : p.1∈m <;> simp [Gram.entryValue,Gram.spinVal,Function.comp_apply,h])
  exact intBin_sum.comp (mapWithInput (f:=fun (p : Mask×Vector) row=>Gram.entryValue p.1.contains row) (snd M V) entry)

attribute [local irreducible] representative in
theorem permitted_poly : ComputableInPolyTime (fun p : TallyRow×Equations×List Bool=>permitted p.1 p.2.1 p.2.2)
    (encPair T (encPair G Bs)) B := by
  let r := fst T (encPair G Bs)
  let mask := representative_poly.comp (snd T (encPair G Bs))
  let tally := read_mask_poly.comp (mask.prod r.fst')
  exact contains r.snd' tally

theorem words_poly (k : Nat) : ComputableInPolyTime (words k) G Bss := by
  let indices := unary_range' (length_list E)
  have names : ComputableInPolyTime (fun g : Equations=>List.range g.length) G M :=
    ((map unary_to_binary).comp indices).of_enc_eq (fun _=>by simp)
  exact (ClosedComponentSqueeze.assignments_poly k).comp names

attribute [local irreducible] words permitted withBits in
theorem denials_poly (k : Nat) : ComputableInPolyTime (fun p : TallyRow×Equations=>denials k p.1 p.2) A D := by
  let p := fst A Bs
  let b := snd A Bs
  let test := permitted_poly.comp (p.fst'.prod (p.snd'.prod b))
  let rejected := filterWithInput (test:=fun (p : TallyRow×Equations) bs=> !permitted p.1 p.2 bs)
    ((words_poly k).comp (snd T G)) (bool_not.comp test)
  exact mapWithInput (f:=fun (p : TallyRow×Equations) bs=>withBits p.2 bs)
    rejected (with_bits_poly.comp (p.snd'.prod b))

attribute [local irreducible] Learn.close denials in
theorem compile_poly (k : Nat) : ComputableInPolyTime (fun p : Nat×TallyRow=>compile k p.1 p.2) X O := by
  let stage := (snd U T).prod Learn.close_poly
  let g := snd T G
  let fits := unary_le' ((length_list E).comp g) (const k)
  exact ((fits.ite ((optionSome D).comp (denials_poly k)) (const (encOut:=O) none)).comp stage).of_enc_eq
    (fun _=>by simp [compile,Function.comp_apply])

#print axioms with_bits_poly
#print axioms representative_poly
#print axioms read_mask_poly
#print axioms permitted_poly
#print axioms compile_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.Period.QuotientRow

