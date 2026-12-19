import ResidualNAEQuadraticParityCoreEventClosureNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins)

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def fastTick (pool : Pins) (s : Bool×Config) : Bool×Config :=
  if s.1 then s else
    let out := step pool s.2
    (out==s.2,out)

theorem fast_tick_projection (pool : Pins) (s : Bool×Config)
    (stable : s.1=true→step pool s.2=s.2) : (fastTick pool s).2=step pool s.2 := by
  cases h : s.1
  · simp [fastTick,h]
  · simp [fastTick,h,stable h]

theorem fast_tick_stable (pool : Pins) (s : Bool×Config)
    (stable : s.1=true→step pool s.2=s.2) :
    (fastTick pool s).1=true→step pool (fastTick pool s).2=(fastTick pool s).2 := by
  cases h : s.1
  · simp only [fastTick,h,Bool.false_eq_true,ite_false,beq_iff_eq]
    intro eq
    rw [eq,eq]
  · simpa [fastTick,h] using stable h

theorem fast_iterate (pool : Pins) (s : Config) (i : Nat) :
    ((fastTick pool)^[i] (false,start s)).2=(step pool)^[i] (start s) ∧
    (((fastTick pool)^[i] (false,start s)).1=true→
      step pool ((fastTick pool)^[i] (false,start s)).2=((fastTick pool)^[i] (false,start s)).2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(fast_tick_projection _ _ ih.2).trans (congrArg (step pool) ih.1),fast_tick_stable _ _ ih.2⟩

def fastCloseWith (pool : Pins) (s : Config) : Config :=
  ((fastTick pool)^[(choiceCount s.2+pool.length)] (false,start s)).2

def fastClose (s : Config) : Config := fastCloseWith (poolOf s) s

theorem fast_close_with_eq (pool : Pins) (s : Config) : fastCloseWith pool s=closeWith pool s :=
  (fast_iterate pool s _).1

theorem fast_close_eq (s : Config) : fastClose s=close s := fast_close_with_eq _ _

private abbrev U := encUnary
private abbrev B := encBool
private abbrev P := encPin
private abbrev Ps := encPins
private abbrev Ds := encDomains
private abbrev C := encConfig
private abbrev F := encPair B C
private abbrev X := encPair Ps C

theorem fast_tick_poly : ComputableInPolyTime (fun p : Pins×(Bool×Config)=>fastTick p.1 p.2)
    (encPair Ps F) F := by
  let src := snd Ps F
  let out := step_poly.comp ((fst Ps F).prod src.snd')
  exact src.fst'.ite src ((beq out src.snd').prod out)

theorem fast_bits (pool : Pins) (s : Config) (i : Nat) :
    (F ((fastTick pool)^[i] (false,start s))).length≤4+2*(Ps (s.1++pool)).length+(Ds s.2).length := by
  have raw : (C ((step pool)^[i] (start s))).length≤2*(Ps (s.1++pool)).length+1+(Ds s.2).length :=
    trace_bits pool s i
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  rw [(fast_iterate pool s i).1]
  omega

theorem fast_close_with_poly : ComputableInPolyTime (fun p : Pins×Config=>fastCloseWith p.1 p.2) X C := by
  let s := snd Ps C
  let pool := fst Ps C
  let count := unary_add' (count_poly.comp s.snd') ((length_list P).comp pool)
  let stock := listAppend' s.fst' pool
  have cap : PolyBounded (fun p : Pins×Config=>(X p).length)
      (fun p=>4+2*(Ps (p.2.1++p.1)).length+(Ds p.2.2).length) :=
    ((PolyBounded.const 4).add ((PolyBounded.const 2).mul stock.polyBounded_length)).add s.snd'.polyBounded_length
  let init := (const (encOut:=B) false).prod (start_poly.comp s)
  let run := iterateWith (step:=fun (p : Pins×Config) g=>fastTick p.1 g)
    (id' (encIn:=X)) count init (fast_tick_poly.comp ((fst X F).fst'.prod (snd X F)))
    cap (fun p i _=>fast_bits p.1 p.2 i)
  exact run.snd'

theorem fast_close_poly : ComputableInPolyTime fastClose C C :=
  fast_close_with_poly.comp (pool_poly.prod id')

#print axioms fast_close_eq
#print axioms fast_bits
#print axioms fast_close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.Trace.EventClosure
