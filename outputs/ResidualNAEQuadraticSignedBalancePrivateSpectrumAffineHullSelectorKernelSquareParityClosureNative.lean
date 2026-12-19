import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityClosure
import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open Direction (encVector)
set_option maxHeartbeats 2800000
attribute [local irreducible] ComputableInPolyTime

private abbrev U := encUnary
private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev C := encPair Ns (encList (encList encRat))
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev R := encOption Vs
private abbrev G := XORSAT.encoding
private abbrev L := encPair N (encPair N B)
private abbrev O := encOption L
private abbrev A := encOption O
private abbrev H := encPair Ns G
private abbrev FS := encPair B R

attribute [local irreducible] choose XORSAT.solve in
theorem action_poly : ComputableInPolyTime (fun p : List Nat×Equations=>action p.1 p.2) H A :=
  (XORSAT.computableInPolyTime_solve.comp (snd Ns G)).ite ((optionSome O).comp choose_poly) (const (encOut:=A) none)

attribute [local irreducible] action rowRows Kernel.prepare liftSystem bad board in
theorem choose_step_poly : ComputableInPolyTime chooseStep Vs A := by
  let stage := (id' (encIn:=Vs)).prod (Kernel.prepare_poly.comp lift_poly)
  let ctx := snd Vs C
  let reject := bad_poly.comp (ctx.snd'.prod ((length_list N).comp ctx.fst'))
  let support := names_poly.comp (fst Vs C)
  let higher := (reject.ite (const (encOut:=A) none) (action_poly.comp (support.prod board_poly))).comp stage
  let localAction := action_poly.comp (names_poly.prod row_rows_poly)
  let rewrap := ((optionSome O).comp (optionSome L)).comp (snd (encPair Vs O) L)
  let branch := optionElimWithInput (body:=fun (_ : System×Option Feedback.Link) link=>some (some link))
    (snd Vs O) (higher.comp (fst Vs O)) rewrap
  have inner : ComputableInPolyTime (fun p : System×Option Feedback.Link=>
      match p.2 with
      | some link=>some (some link)
      | none=>
        let high := Kernel.prepare (liftSystem p.1)
        if bad high.2 high.1.length then none else action (names p.1) (board p.1 high))
      (encPair Vs O) A := by
    apply branch.of_enc_eq
    intro p
    cases p.2 <;> simp
  apply (optionElimWithInput (body:=fun vs (found : Option Feedback.Link)=>
    match found with
    | some link=>some (some link)
    | none=>
      let high := Kernel.prepare (liftSystem vs)
      if bad high.2 high.1.length then none else action (names vs) (board vs high))
    localAction (const (encOut:=A) none) inner).of_enc_eq
  intro vs
  cases h : action (names vs) (rowRows vs) with
  | none => simp [chooseStep,h]
  | some found => cases found <;> simp [chooseStep,h]

attribute [local irreducible] chooseStep Feedback.mergeSystem in
theorem step_poly : ComputableInPolyTime step Vs R := by
  let code := Feedback.merge_system_poly.comp ((snd (encPair Vs O) L).prod (fst (encPair Vs O) L).fst')
  let result := optionElimWithInput (body:=fun (p : System×Option Feedback.Link) link=>Feedback.mergeSystem link p.1)
    (snd Vs O) (fst Vs O) code
  exact optionMapWithInput (f:=fun (vs : System) link=>link.elim vs (fun p=>Feedback.mergeSystem p vs)) choose_step_poly result

attribute [local irreducible] step in
theorem tick_poly : ComputableInPolyTime tick R R := by
  apply (optionElimWithInput (body:=fun (_ : Option System) vs=>step vs)
    (id' (encIn:=R)) (const (encOut:=R) none) (step_poly.comp (snd R Vs))).of_enc_eq
  intro s
  cases s <;> rfl

attribute [local irreducible] tick in
theorem fast_tick_poly : ComputableInPolyTime fastTick FS FS := by
  let stage := (snd B R).prod (tick_poly.comp (snd B R))
  let next := (beq (snd R R) (fst R R)).prod (snd R R)
  exact (fst B R).ite id' (next.comp stage)

def storage (n : Nat) : Nat := Feedback.storageCap n+3

theorem iterate_storage (vs : System) (n : Nat) :
    (FS (fastTick^[n] (false,some vs))).length ≤ storage (Vs vs).length := by
  let state := fastTick^[n] (false,some vs)
  have shape : state.2=tick^[n] (some vs) := (fast_replay vs n).1
  have bound : (R state.2).length ≤ Feedback.storageCap (Vs vs).length := by
    rw [shape]
    cases h : tick^[n] (some vs) with
    | none => simp [encOption_none]
    | some current =>
      rw [encOption_some,List.length_cons]
      exact Feedback.bounded_size vs current (reachable_bounded vs n current h)
  change (FS state).length≤_
  rw [length_encPair]
  have bit : (B state.1).length=1 := by cases state.1 <;> rfl
  rw [bit]
  unfold storage
  omega

private theorem storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>storage (Vs vs).length) := by
  unfold storage Feedback.storageCap Feedback.rowCap
  have n : PolyBounded (fun vs : System=>(Vs vs).length) (fun vs=>(Vs vs).length) := .self
  let r := n.mul (((PolyBounded.const 2).mul (((PolyBounded.const 4).mul n).add (.const 3))).add (.const 1))
  exact ((n.mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1)).add (.const 3)

attribute [local irreducible] fastTick names in
theorem close_poly : ComputableInPolyTime close Vs R := by
  let initial := (const (encOut:=B) false).prod (optionSome Vs)
  have whole : ComputableInPolyTime (fun vs : System=>fastTick^[(names vs).length+1] (false,some vs)) Vs FS :=
    ComputableInPolyTime.iterate (count:=fun vs=>(names vs).length+1) (init:=fun vs=>(false,some vs))
      (step:=fastTick) (unary_add' ((length_list N).comp names_poly) (const 1)) initial fast_tick_poly storage_poly
      (fun vs n _=>iterate_storage vs n)
  exact (snd B R).comp whole

#print axioms action_poly
#print axioms choose_step_poly
#print axioms step_poly
#print axioms fast_tick_poly
#print axioms iterate_storage
#print axioms close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity

