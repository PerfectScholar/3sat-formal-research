import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackClosure

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Eqn Equations encEqn)
open Direction (encVector)
set_option maxHeartbeats 2200000
attribute [local irreducible] ComputableInPolyTime

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev E := encEqn
private abbrev G := XORSAT.encoding
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev R := encOption G
private abbrev X := encPair Vs G
private abbrev P := encPair Ns (encPair Vs C)

theorem phase_poly : ComputableInPolyTime phase Ns B :=
  XORSAT.computableInPolyTime_sum.comp
    (mapToBitsWithInput (f:=fun (_ : List Nat) (_ : Nat)=>true) id' (const (encOut:=B) true))

attribute [local irreducible] mask phase in
theorem pull_poly : ComputableInPolyTime pull E E := by
  let vars := encAffineEquation_vars_polyTime N (id' (encIn:=E))
  let rhs := encAffineEquation_rhs_polyTime N (id' (encIn:=E))
  let out := (flatten N).comp ((map mask_poly).comp vars)
  let bit := bool_xor.comp (rhs.prod (phase_poly.comp vars))
  exact (encAffineEquation_mk_polyTime N out bit).of_enc_eq
    (fun e=>by simp [pull,List.flatMap_def,Bool.add_eq_xor,Function.comp_apply])

attribute [local irreducible] pull Precision.newRows in
theorem pulled_rows_poly : ComputableInPolyTime pulledRows Vs G :=
  (map pull_poly).comp Precision.new_rows_poly

attribute [local irreducible] Saturation.normalize pairRows pulledRows in
theorem learned_prepared_poly : ComputableInPolyTime (fun p : List Nat×System×Context=>learnedPrepared p.1 p.2.1 p.2.2) P G := by
  let ns := fst Ns (encPair Vs C)
  let q := (snd Ns (encPair Vs C)).fst'
  let ctx := (snd Ns (encPair Vs C)).snd'
  let both := listAppend' (pair_rows_poly.comp ctx) (pulled_rows_poly.comp q)
  exact Saturation.normalize_poly.comp (ns.prod both)

private abbrev H := encPair X Vs
private abbrev J := encPair H C

attribute [local irreducible] Saturation.quotient Kernel.prepare learnedPrepared Saturation.extend XORSAT.solve bad in
theorem step_poly : ComputableInPolyTime (fun p : System×Equations=>step p.1 p.2) X R := by
  let ok := XORSAT.computableInPolyTime_solve.comp (snd Vs G)
  let stage := (id' (encIn:=X)).prod Saturation.quotient_poly
  let prepared := ((id' (encIn:=H)).prod (Kernel.prepare_poly.comp (snd X Vs))).comp stage
  let ctx := snd H C
  let source := (fst H C).fst'
  let q := (fst H C).snd'
  let ns := names_poly.comp source.fst'
  let reject := bad_poly.comp (ctx.snd'.prod ((length_list N).comp ctx.fst'))
  let learn := learned_prepared_poly.comp (ns.prod (q.prod ctx))
  let more := Saturation.extend_poly.comp (source.snd'.prod learn)
  let inner := reject.ite (const (encOut:=R) none) ((optionSome G).comp more)
  exact ok.ite (inner.comp prepared) (const (encOut:=R) none)

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime (fun p : System×Option Equations=>tick p.1 p.2) (encPair Vs R) R := by
  let ctx := fst (encPair Vs R) G
  let g := snd (encPair Vs R) G
  apply (optionElimWithInput (body:=fun (p : System×Option Equations) g=>step p.1 g)
    (snd Vs R) (const (encOut:=R) none) (step_poly.comp (ctx.fst'.prod g))).of_enc_eq
  intro p
  cases p.2 <;> rfl

theorem reachable_size (vs : System) (n : Nat) :
    (R ((tick vs)^[n] (some (Precision.initial vs)))).length ≤ Saturation.storage (Ns (names vs)).length := by
  have valid := iterate_valid vs (some (Precision.initial vs)) n (Precision.initial_invariant vs)
  cases h : (tick vs)^[n] (some (Precision.initial vs)) with
  | none => simp [encOption_none,Saturation.storage]
  | some g =>
    rw [encOption_some,List.length_cons]
    rw [h] at valid
    exact Saturation.board_size vs g valid

private theorem storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>Saturation.storage (Ns (names vs)).length) := by
  unfold Saturation.storage Saturation.rowCap
  have n := names_poly.polyBounded_length
  let r := ((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))).add (.const 2)
  exact (((n.add (.const 1)).mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1))

attribute [local irreducible] Precision.initial tick names in
theorem close_poly : ComputableInPolyTime close Vs R :=
  ComputableInPolyTime.iterateWith (step:=fun vs state=>tick vs state) (id' (encIn:=Vs))
    (unary_add' ((length_list N).comp names_poly) (const 2)) ((optionSome G).comp Precision.initial_poly)
    tick_poly storage_poly (fun vs n _=>reachable_size vs n)

#print axioms phase_poly
#print axioms pull_poly
#print axioms pulled_rows_poly
#print axioms learned_prepared_poly
#print axioms step_poly
#print axioms tick_poly
#print axioms reachable_size
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

