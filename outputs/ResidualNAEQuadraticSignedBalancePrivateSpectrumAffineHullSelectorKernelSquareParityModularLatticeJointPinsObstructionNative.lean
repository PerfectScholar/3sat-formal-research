import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsNative
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityModularLatticeJointPinsObstruction

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

open Cslib Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 3000000
attribute [local irreducible] ComputableInPolyTime

theorem remove_poly : ComputableInPolyTime (fun p : List Nat×Nat=>removeCoord p.1 p.2) (encPair Us U) Us := by
  let q := fst (encPair Us U) U
  let j := snd (encPair Us U) U
  exact filterWithInput (test:=fun (p : List Nat×Nat) j=> !(j==p.2)) (fst Us U) (bool_not.comp (beq j q.snd'))

attribute [local irreducible] directionTest removeCoord in
theorem trim_step_poly : ComputableInPolyTime (fun p : PinInput×Nat=>trimStep p.1.1 p.1.2.1 p.1.2.2 p.2) (encPair PI U) Us := by
  let p := fst PI U
  let i := snd PI U
  let candidate := remove_poly.comp (p.snd'.snd'.prod i)
  let stage := p.prod candidate
  let q := fst PI Us
  let rest := snd PI Us
  let test := direction_test_poly.comp (q.fst'.prod (q.snd'.fst'.prod rest))
  exact (test.ite q.snd'.snd' rest).comp stage

theorem trim_size (n : Nat) (rs : Rows) (kept : List Nat) (i : Nat) :
    (Us (trimStep n rs kept i)).length≤(Us kept).length := by
  unfold trimStep
  cases h : directionTest n rs (removeCoord kept i)
  · simp only [h,Bool.false_eq_true,ite_false]
    exact length_encList_sublist U (List.filter_sublist (l:=kept) (p:=fun j=> !(j==i)))
  · simp [h]

attribute [local irreducible] trimStep in
theorem shrink_poly : ComputableInPolyTime (fun p : PinInput=>shrink p.1 p.2.1 p.2.2) PI Us := by
  let list := (snd U (encPair Rs Us)).snd'
  have step : ComputableInPolyTime (fun p : (PinInput×List Nat)×Nat=>
      trimStep p.1.1.1 p.1.1.2.1 p.1.2 p.2) (encPair (encPair PI Us) U) Us := by
    let q := fst (encPair PI Us) U
    let p := q.fst'
    let ctx := p.fst'.prod (p.snd'.fst'.prod q.snd')
    exact trim_step_poly.comp (ctx.prod (snd (encPair PI Us) U))
  unfold shrink
  refine foldlWithInput_of_bounded_growth (encA:=U) (encL:=Us) (encB:=Us)
    (list:=fun p : PinInput=>p.2.2) (step:=fun p : PinInput=>trimStep p.1 p.2.1)
    (growth:=fun _=>0) list ⟨list,step,inferInstance,inferInstance⟩ ⟨PolyBounded.const 0,?_⟩
  intro p kept i _
  simpa using trim_size p.1 p.2.1 kept i

attribute [local irreducible] shrink in
theorem minimal_set_poly : ComputableInPolyTime (fun p : PinInput=>minimalSet p.1 p.2.1 p.2.2) PI Us := by
  let q := snd U (encPair Rs Us)
  exact shrink_poly.comp ((fst U (encPair Rs Us)).prod (q.fst'.prod ((AutarkyProfile.dedup_poly U).comp q.snd')))

abbrev PN := encOption U
abbrev Bad := encOption PN
abbrev Ob := encOption (encPair Us PN)

attribute [local irreducible] sharedDivisor unitQuery in
theorem missing_unit_poly : ComputableInPolyTime (fun p : PinInput=>missingUnit p.1 p.2.1 p.2.2) PI PN := by
  let pred := bool_not.comp unit_query_poly
  let rows := (fst PI I).snd'.snd'
  let scan := findWithInput (test:=fun (p : PinInput×Int) i=> !(unitQuery p.1.1 p.1.2.1 p.1.2.2 p.2 i)) rows pred
  exact scan.comp ((id' (encIn:=PI)).prod shared_divisor_poly)

attribute [local irreducible] integerSolve missingUnit pinSystem in
theorem forbidden_pattern_poly : ComputableInPolyTime (fun p : PinInput=>forbiddenPattern p.1 p.2.1 p.2.2) PI Bad := by
  let zero := integer_solve_poly.comp ((fst U (encPair Rs Us)).prod zero_system_poly)
  let miss := optionMapWithInput (f:=fun (_ : PinInput) i=>some i) missing_unit_poly
    ((optionSome U).comp (snd PI U))
  exact (zero.ite miss (const (encOut:=Bad) (some none))).of_enc_eq (fun p=>by
    cases h : integerSolve p.1 (pinSystem p.1 p.2.1 p.2.2 (fun _=>0)) <;> simp [forbiddenPattern,h])

attribute [local irreducible] validPins directionTest minimalSet forbiddenPattern in
theorem obstruction_poly : ComputableInPolyTime (fun p : PinInput=>obstruction p.1 p.2.1 p.2.2) PI Ob := by
  let n := fst U (encPair Rs Us)
  let p := snd U (encPair Rs Us)
  let guard := bool_and' (valid_pins_poly.comp (n.prod p.snd')) (bool_not.comp direction_test_poly)
  let small := n.prod (p.fst'.prod minimal_set_poly)
  let emit := optionMapWithInput (f:=fun (p : PinInput) bad=>(p.2.2,bad)) forbidden_pattern_poly
    ((fst PI PN).snd'.snd'.prod (snd PI PN))
  apply (guard.ite (emit.comp small) (const (encOut:=Ob) none)).of_enc_eq
  intro p
  cases h : validPins p.1 p.2.2 && !(directionTest p.1 p.2.1 p.2.2) <;> simp [obstruction,h]

#print axioms remove_poly
#print axioms trim_step_poly
#print axioms trim_size
#print axioms shrink_poly
#print axioms minimal_set_poly
#print axioms missing_unit_poly
#print axioms forbidden_pattern_poly
#print axioms obstruction_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.Modular.Lattice.JointPins

