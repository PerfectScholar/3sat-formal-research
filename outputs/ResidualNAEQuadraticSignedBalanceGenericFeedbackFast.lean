import ResidualNAEQuadraticSignedBalanceGenericFeedback

namespace CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.GenericFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Feedback (State Models OptionModels scopeNames)
open AffineFeedback (measure measure_poly)
open Constraint (encVertices encBalances)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Marked := Bool×Option State

def fastTick (run : Rule) (ns : List Nat) (s : Marked) : Marked :=
  if s.1 then s else
    let out := tick run ns s.2
    (out==s.2,out)

theorem fast_projection (run : Rule) (ns : List Nat) (s : Marked)
    (stable : s.1=true→tick run ns s.2=s.2) :
    (fastTick run ns s).2=tick run ns s.2 := by
  cases h : s.1
  · simp [fastTick,h]
  · simp [fastTick,h,stable h]

theorem fast_stable (run : Rule) (ns : List Nat) (s : Marked)
    (stable : s.1=true→tick run ns s.2=s.2) :
    (fastTick run ns s).1=true→tick run ns (fastTick run ns s).2=(fastTick run ns s).2 := by
  cases h : s.1
  · simp only [fastTick,h,Bool.false_eq_true,ite_false,beq_iff_eq]
    intro same
    rw [same,same]
  · simpa [fastTick,h] using stable h

theorem fast_iterate (run : Rule) (ns : List Nat) (s : State) (i : Nat) :
    ((fastTick run ns)^[i] (false,some s)).2=(tick run ns)^[i] (some s) ∧
    (((fastTick run ns)^[i] (false,some s)).1=true→
      tick run ns ((fastTick run ns)^[i] (false,some s)).2=((fastTick run ns)^[i] (false,some s)).2) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨(fast_projection _ _ _ ih.2).trans (congrArg (tick run ns) ih.1),fast_stable _ _ _ ih.2⟩

def fastClose (run : Rule) (s : State) : Option State :=
  ((fastTick run (scopeNames s))^[measure (scopeNames s) s+1] (false,some s)).2

theorem fast_close_eq (run : Rule) (s : State) : fastClose run s=close run s :=
  (fast_iterate run (scopeNames s) s _).1

theorem fast_close_exact {run : Rule} (g : Good run) (s : State) (a : Nat→Bool) :
    OptionModels (fastClose run s) a↔Models s a := by
  rw [fast_close_eq,close_exact g]

theorem fast_close_fixed (run : Rule) (s : State) :
    tick run (scopeNames s) (fastClose run s)=fastClose run s := by
  rw [fast_close_eq]
  exact close_fixed run s

private abbrev N := encNat
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev S := Feedback.encState
private abbrev O := encOption S
private abbrev M := encPair B O
private abbrev X := encPair Ns S

theorem fast_tick_poly {run : Rule}
    (native : ComputableInPolyTime (fun p : List Nat×State=>run p.1 p.2) X O) :
    ComputableInPolyTime (fun p : List Nat×Marked=>fastTick run p.1 p.2) (encPair Ns M) M := by
  let src := snd Ns M
  let out := (tick_poly native).comp ((fst Ns M).prod src.snd')
  exact src.fst'.ite src ((beq out src.snd').prod out)

def fastCap (s : State) : Nat := 3+Feedback.cap s

theorem fast_cap_poly : PolyBounded (fun s : State=>(S s).length) fastCap :=
  (PolyBounded.const 3).add Feedback.cap_poly

theorem fast_cap_reachable {run : Rule} (g : Good run) (s : State) (i : Nat) :
    (M ((fastTick run (scopeNames s))^[i] (false,some s))).length≤fastCap s := by
  have bound := cap_reachable g s i
  change (O ((tick run (scopeNames s))^[i] (some s))).length≤Feedback.cap s at bound
  rw [length_encPair,encBool_apply]
  simp only [List.length_singleton]
  rw [(fast_iterate run (scopeNames s) s i).1]
  unfold fastCap
  omega

theorem fast_close_poly {run : Rule} (g : Good run)
    (native : ComputableInPolyTime (fun p : List Nat×State=>run p.1 p.2) X O) :
    ComputableInPolyTime (fastClose run) S O := by
  let count := unary_add' (measure_poly.comp (Feedback.scope_poly.prod id')) (const 1)
  let init := (const (encOut:=B) false).prod ((optionSome S).comp id')
  have h := iterateWith (step:=fastTick run) Feedback.scope_poly count init (fast_tick_poly native)
    fast_cap_poly (fun s i _=>fast_cap_reachable g s i)
  exact h.snd'

#print axioms fast_close_eq
#print axioms fast_close_exact
#print axioms fast_close_fixed
#print axioms fast_cap_reachable
#print axioms fast_close_poly

end CanonicalResidual.NAE.QuadraticStar.Batch.ParityCore.SignedClique.BalanceExchange.GenericFeedback

