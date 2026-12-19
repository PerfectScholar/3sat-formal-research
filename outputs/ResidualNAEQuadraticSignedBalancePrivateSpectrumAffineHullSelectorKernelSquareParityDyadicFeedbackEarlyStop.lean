import ResidualNAEQuadraticSignedBalancePrivateSpectrumAffineHullSelectorKernelSquareParityDyadicFeedbackNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.PhaseJoin.AffineRows (Equations)
open Direction (encVector)
set_option maxHeartbeats 1900000
attribute [local irreducible] ComputableInPolyTime

abbrev FastState := Bool×Option Equations

def fastTick (vs : System) (s : FastState) : FastState :=
  if s.1 then s else
    let next := tick vs s.2
    (next==s.2,next)

def Consistent (vs : System) (s : FastState) : Prop := s.1=true→tick vs s.2=s.2

theorem fast_consistent (vs : System) (s : FastState) (valid : Consistent vs s) : Consistent vs (fastTick vs s) := by
  by_cases h : s.1=true
  · simpa [fastTick,h] using valid
  · have z : fastTick vs s=(tick vs s.2==s.2,tick vs s.2) := by simp [fastTick,h]
    unfold Consistent
    rw [z]
    intro eq
    have same : tick vs s.2=s.2 := beq_iff_eq.mp eq
    exact congrArg (tick vs) same

theorem fast_next (vs : System) (s : FastState) (valid : Consistent vs s) : (fastTick vs s).2=tick vs s.2 := by
  by_cases h : s.1=true
  · simp [fastTick,h,valid h]
  · simp [fastTick,h]

theorem fast_replay (vs : System) (state : Option Equations) (n : Nat) :
    (((fastTick vs)^[n] (false,state)).2=(tick vs)^[n] state) ∧
      Consistent vs ((fastTick vs)^[n] (false,state)) := by
  induction n with
  | zero => exact ⟨rfl,by simp [Consistent]⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(fast_next _ _ ih.2).trans (congrArg (tick vs) ih.1),fast_consistent _ _ ih.2⟩

theorem fast_stops (vs : System) (s : FastState) (h : s.1=true) :
    fastTick vs s=s := by simp [fastTick,h]

def fastClose (vs : System) : Option Equations :=
  ((fastTick vs)^[(names vs).length+2] (false,some (Precision.initial vs))).2

theorem fast_close_eq (vs : System) : fastClose vs=close vs := (fast_replay vs _ _).1

def runFast (k : Nat) (vs : System) : Option Bool :=
  match fastClose vs with
  | none => some false
  | some g => Kernel.runSystem k (Saturation.quotient vs g)

theorem run_fast_eq (k : Nat) (vs : System) : runFast k vs=runSystem k vs := by
  unfold runFast runSystem
  rw [fast_close_eq]
  cases close vs <;> rfl

theorem run_fast_exact (k : Nat) (vs : System) (b : Bool) (hit : runFast k vs=some b) :
    b=true↔∃ a,Satisfies vs a := run_exact k vs b (by simpa [run_fast_eq] using hit)

private abbrev N := encNat
private abbrev U := encUnary
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev G := XORSAT.encoding
private abbrev R := encOption G
private abbrev V := encVector
private abbrev Vs := encList V
private abbrev FS := encPair B R

attribute [local irreducible] tick in
theorem fast_tick_poly : ComputableInPolyTime (fun p : System×FastState=>fastTick p.1 p.2) (encPair Vs FS) FS := by
  let state := snd Vs FS
  let prior := state.snd'
  let stage := prior.prod (tick_poly.comp ((fst Vs FS).prod prior))
  let next := (beq (snd R R) (fst R R)).prod (snd R R)
  exact state.fst'.ite state (next.comp stage)

theorem fast_size (vs : System) (n : Nat) :
    (FS ((fastTick vs)^[n] (false,some (Precision.initial vs)))).length≤Saturation.storage (Ns (names vs)).length+3 := by
  let s := (fastTick vs)^[n] (false,some (Precision.initial vs))
  have shape : s.2=(tick vs)^[n] (some (Precision.initial vs)) := (fast_replay vs _ _).1
  have cap : (R s.2).length≤Saturation.storage (Ns (names vs)).length := by
    rw [shape]
    exact reachable_size vs n
  change (FS s).length≤_
  rw [length_encPair]
  have bit : (B s.1).length=1 := by cases s.1 <;> rfl
  rw [bit]
  omega

private theorem fast_storage_poly : PolyBounded (fun vs : System=>(Vs vs).length)
    (fun vs=>Saturation.storage (Ns (names vs)).length+3) := by
  unfold Saturation.storage Saturation.rowCap
  have n := names_poly.polyBounded_length
  let r := ((PolyBounded.const 2).mul (n.mul (((PolyBounded.const 2).mul n).add (.const 1)))).add (.const 2)
  exact ((((n.add (.const 1)).mul (((PolyBounded.const 2).mul r).add (.const 1))).add (.const 1))).add (.const 3)

attribute [local irreducible] fastTick Precision.initial names in
theorem fast_close_poly : ComputableInPolyTime fastClose Vs R := by
  let start := (const (encOut:=B) false).prod ((optionSome G).comp Precision.initial_poly)
  have iter : ComputableInPolyTime (fun vs : System=>(fastTick vs)^[(names vs).length+2]
      (false,some (Precision.initial vs))) Vs FS :=
    ComputableInPolyTime.iterateWith (step:=fun vs s=>fastTick vs s) (id' (encIn:=Vs))
      (unary_add' ((length_list N).comp names_poly) (const 2)) start
      fast_tick_poly fast_storage_poly (fun vs n _=>fast_size vs n)
  exact (snd B R).comp iter

#print axioms fast_replay
#print axioms fast_stops
#print axioms fast_close_eq
#print axioms run_fast_exact
#print axioms fast_tick_poly
#print axioms fast_size
#print axioms fast_close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.PrivateSpectrum.AffineHull.Selector.Kernel.Square.Parity.Dyadic.ProductFeedback



