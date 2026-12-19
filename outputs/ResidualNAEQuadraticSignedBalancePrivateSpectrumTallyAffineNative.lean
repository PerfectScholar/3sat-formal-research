import ResidualNAEQuadraticSignedBalancePrivateSpectrumTallyAffine
import ResidualNAEQuadraticSignedBalanceWidePortParityBankNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Gram (Vector Weight)
open Constraint (encVertices)
open Direction (TallyRow TallyRows TallyState encVector encTallyRow encTallyRows encTallyState)
open Global (MaskState encMaskState)
open TallyBank (ValidState)
open CanonicalResidual.PhaseJoin.AffineRows (Eqn encEqn)
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev I := encIntBin
private abbrev Is := encList I
private abbrev B := encBool
private abbrev W := encPair N I
private abbrev V := encVector
private abbrev T := encTallyRow
private abbrev Ts := encTallyRows
private abbrev S := encTallyState
private abbrev G := XORSAT.encoding
private abbrev E := encEqn
private abbrev OE := encOption E
private abbrev O := encOption B
private abbrev P := encPair V B
private abbrev Match := encPair U (encPair T B)
private abbrev Q := encPair U T
private abbrev Qs := encPair U Ts
private abbrev X := encPair U S

theorem parity_core_poly : ComputableInPolyTime parityCore V encVertices := by
  have odd : ComputableInPolyTime (fun p : Weight=>decide (p.2%2=1)) W B :=
    beq (intBin_mod' (snd N I) (const 2)) (const 1)
  exact (map ((fst N I).prod (const true))).comp (filter odd)

theorem residue_poly : ComputableInPolyTime (fun q : Vector×Bool×Int=>residue q.1 q.2.1 q.2.2)
    (encPair V (encPair B I)) B := by
  let v := fst V (encPair B I)
  let b := (snd V (encPair B I)).fst'
  let z := (snd V (encPair B I)).snd'
  let shifted := intBin_add' z (PrimitiveModFour.weight_sum_poly.comp v)
  have out := beq (intBin_mod' shifted (const 4)) (b.ite (const (encOut:=I) 2) (const 0))
  exact out.of_enc_eq (fun q=>by rcases q with ⟨v,b,z⟩; cases b <;> rfl)

theorem equation_poly : ComputableInPolyTime (fun q : Vector×Bool=>equation q.1 q.2) P E :=
  WidePortObstruction.ParityRow.Bank.equation_poly.comp ((parity_core_poly.comp (fst V B)).prod (snd V B))

theorem match_poly : ComputableInPolyTime (fun q : Nat×TallyRow×Bool=>matchParity q.1 q.2.1 q.2.2) Match B := by
  let q := fst Match I
  let z := snd Match I
  let r := q.snd'.fst'
  let domain := contains r.snd' z
  let residue := residue_poly.comp (r.fst'.prod (q.snd'.snd'.prod z))
  let live := TallyProject.reachable_poly.comp ((fst U (encPair T B)).prod (snd U (encPair T B)).fst'.fst')
  exact allWithInput (test:=fun (q : Nat×TallyRow×Bool) z=>q.2.1.2.contains z==TallyAffine.residue q.2.1.1 q.2.2 z)
    live (beq domain residue)

theorem classify_poly : ComputableInPolyTime (fun q : Nat×TallyRow=>classify q.1 q.2) Q OE := by
  let cap := fst U T
  let r := snd U T
  let falseMatch := match_poly.comp (cap.prod (r.prod (const false)))
  let trueMatch := match_poly.comp (cap.prod (r.prod (const true)))
  let f := (optionSome E).comp (equation_poly.comp (r.fst'.prod (const false)))
  let t := (optionSome E).comp (equation_poly.comp (r.fst'.prod (const true)))
  exact falseMatch.ite f (trueMatch.ite t (const none))

theorem known_poly : ComputableInPolyTime (fun q : Nat×TallyRows=>known q.1 q.2) Qs G := by
  let cap := (fst Qs T).fst'
  let cls := classify_poly.comp (cap.prod (snd Qs T))
  let toList := (ComputableInDegree.optionToList E).computableInPolyTime.comp cls
  let blocks := mapWithInput (f:=fun (q : Nat×TallyRows) r=>(classify q.1 r).toList) (snd U Ts) toList
  exact ((flatten E).comp blocks).of_enc_eq (fun _=>by
    simp [known,List.filterMap_eq_flatMap_toList,List.flatMap_def]
    rfl)

theorem kept_poly : ComputableInPolyTime (fun q : Nat×TallyRows=>kept q.1 q.2) Qs Ts := by
  let cap := (fst Qs T).fst'
  let cls := classify_poly.comp (cap.prod (snd Qs T))
  have test : ComputableInPolyTime (fun q : (Nat×TallyRows)×TallyRow=>(classify q.1.1 q.2).isNone) (encPair Qs T) B :=
    (bool_not.comp (optionIsSome cls)).of_enc_eq (fun q=>by cases h : classify q.1.1 q.2 <;> simp [Function.comp_apply,h])
  exact filterWithInput (test:=fun (q : Nat×TallyRows) r=>(classify q.1 r).isNone) (snd U Ts) test

theorem reduce_poly : ComputableInPolyTime (fun q : Nat×TallyState=>reduce q.1 q.2) X S := by
  let src := snd U S
  let args := (fst U S).prod src.snd'
  exact (listAppend' src.fst' (known_poly.comp args)).prod (kept_poly.comp args)

theorem decide_affine_poly : ComputableInPolyTime decideAffine S O := by
  let sat := XORSAT.computableInPolyTime_solve.comp (fst G Ts)
  let empty := (listIsEmpty' T).comp (snd G Ts)
  exact sat.ite (empty.ite (const (some true)) (const none)) (const (some false))

theorem solve_poly : ComputableInPolyTime (fun q : Nat×TallyState=>solve q.1 q.2) X O :=
  decide_affine_poly.comp reduce_poly

def solveMask (s : MaskState) : Option Bool := solve (TallyProject.budget s) (TallyBank.Closure.maskRun s)

theorem solve_mask_exact (s : MaskState) (b : Bool) (hit : solveMask s=some b) : b=true↔∃ a,Global.MaskModels s a := by
  have base := TallyProject.reduce_valid s
  have valid : ValidState (TallyProject.budget s) (TallyBank.Closure.maskRun s) := by
    unfold TallyBank.Closure.maskRun
    rw [TallyBank.Closure.run_eq _ _ base]
    exact TallyBank.Closure.iterate_valid _ _ _ base
  exact (solve_exact _ _ b valid hit).trans (TallyBank.Closure.mask_run_exact s)

attribute [local irreducible] solve TallyBank.Closure.maskRun in
theorem solve_mask_poly : ComputableInPolyTime solveMask encMaskState O := by
  unfold solveMask
  exact solve_poly.comp (TallyProject.budget_poly.prod TallyBank.Closure.mask_run_poly)

#print axioms parity_core_poly
#print axioms classify_poly
#print axioms reduce_poly
#print axioms solve_poly
#print axioms solve_mask_exact
#print axioms solve_mask_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.TallyAffine
