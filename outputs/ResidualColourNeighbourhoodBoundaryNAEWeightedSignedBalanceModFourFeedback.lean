import ResidualNAEQuadraticSignedBalanceModFourFeedback
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedBalanceAffineFeedback

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceModFourFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open ParityCore.Trace
open ParityCore.SignedClique.BalanceExchange
open ParityCore.SignedClique.Constraint (Models)
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Cfg := ParityCore.SignedClique.Constraint.Config

def augment (c : Cfg) : Option Cfg :=
  let first := EventClosure.fastClose (c.1,c.2.1)
  (ModFourFeedback.close (first.1,c.2.2)).map (fun q=>(q.1,first.2,q.2))

theorem augment_exact (c : Cfg) (a : Nat→Bool) :
    SignedBalanceFeedback.optionModels (augment c) a↔Models c a := by
  let first := EventClosure.fastClose (c.1,c.2.1)
  have event : EventClosure.Models first a↔EventClosure.Models (c.1,c.2.1) a := by
    rw [show first=EventClosure.fastClose (c.1,c.2.1) from rfl,
      EventClosure.fast_close_eq,EventClosure.close_models]
  have af := ModFourFeedback.close_exact (first.1,c.2.2) a
  change SignedBalanceFeedback.optionModels
    ((ModFourFeedback.close (first.1,c.2.2)).map (fun q=>(q.1,first.2,q.2))) a↔Models c a
  cases h : ModFourFeedback.close (first.1,c.2.2) with
  | none =>
    rw [h] at af
    simp only [Feedback.OptionModels] at af
    simp only [Option.map_none,SignedBalanceFeedback.optionModels,false_iff]
    intro fit
    have m := event.mpr ⟨fit.1,fit.2.1⟩
    exact af.mpr ⟨m.1,fit.2.2⟩
  | some q =>
    rw [h] at af
    change Feedback.Models q a↔Feedback.Models (first.1,c.2.2) a at af
    change Models (q.1,first.2,q.2) a↔Models c a
    constructor
    · rintro ⟨base,dom,bal⟩
      obtain ⟨fb,oldBal⟩ := af.mp ⟨base,bal⟩
      obtain ⟨oldBase,oldDom⟩ := event.mp ⟨fb,dom⟩
      exact ⟨oldBase,oldDom,oldBal⟩
    · rintro ⟨base,dom,bal⟩
      obtain ⟨fb,fd⟩ := event.mpr ⟨base,dom⟩
      obtain ⟨newBase,newBal⟩ := af.mpr ⟨fb,bal⟩
      exact ⟨newBase,fd,newBal⟩

def solveConfig (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match augment c with
  | none => some false
  | some out => SignedBalanceFeedback.solveConfig k f out

theorem solve_config_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (g : Good f) (b : Bool)
    (hit : solveConfig k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : augment c with
  | none =>
    have bf : b=false := by simpa [solveConfig,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit,_⟩
    have no := (augment_exact c a).mpr fit
    simp [h,SignedBalanceFeedback.optionModels] at no
  | some out =>
    have ans : SignedBalanceFeedback.solveConfig k f out=some b := by simpa [solveConfig,h] using hit
    rw [SignedBalanceFeedback.solve_config_exact k f out g b ans]
    apply exists_congr
    intro a
    exact and_congr (by simpa [h,SignedBalanceFeedback.optionModels] using augment_exact c a) Iff.rfl

def inspect (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if 2*t=SignedCliqueAccount.scaledLower f then solveConfig k f (SignedCliqueConstraint.prepare f) else none

theorem inspect_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : inspect k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases eq : 2*t=SignedCliqueAccount.scaledLower f
  · exact (solve_config_exact k f _ g b (by simpa [inspect,eq] using hit)).trans
      (SignedCliqueConstraint.saturation_exact f t g eq).symm
  · simp [inspect,eq] at hit

def solve (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (inspect k (MassClosure.start f) t).orElse fun _=>
      (inspect k (SignedCliqueClosure.core f t) t).orElse fun _=>SignedBalanceAffineFeedback.solve k f t
  else none

theorem solve_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solve k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases early : inspect k (MassClosure.start f) t with
    | some c =>
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      exact (inspect_exact k _ _ (MassClosure.start_good f) _ (by simpa [solve,ok,early] using hit)).trans eq
    | none =>
      cases later : inspect k (SignedCliqueClosure.core f t) t with
      | none => exact SignedBalanceAffineFeedback.solve_exact k _ _ _ (by simpa [solve,ok,early,later] using hit)
      | some c =>
        have answer : inspect k (SignedCliqueClosure.core f t) t=some b := by simpa [solve,ok,early,later] using hit
        have good := MassClosure.rounds_good SignedCliqueClosure.next_spec f t (Opposed.positions f)
        exact (inspect_exact k _ _ good _ answer).trans (SignedCliqueClosure.core_exact f t ok)
  · simp [solve,ok] at hit

private abbrev N := encNat
private abbrev B := encBool
private abbrev I := encIntBin
private abbrev Ps := ParityCore.encPins
private abbrev Ds := ParityCore.Trace.encDomains
private abbrev Bs := ParityCore.SignedClique.Constraint.encBalances
private abbrev C := ParityCore.SignedClique.Constraint.encConfig
private abbrev F := Feedback.encState
private abbrev Ws := encList (encPair (encClause N) I)
private abbrev X := encPair Ws I
private abbrev O := encOption B

attribute [local irreducible] ModFourFeedback.close EventClosure.fastClose in
theorem augment_poly : ComputableInPolyTime augment C (encOption C) := by
  let first := EventClosure.fast_close_poly.comp ((fst Ps (encPair Ds Bs)).prod (snd Ps (encPair Ds Bs)).fst')
  have af : ComputableInPolyTime (fun c : Cfg=>ModFourFeedback.close ((EventClosure.fastClose (c.1,c.2.1)).1,c.2.2))
      C (encOption F) := ModFourFeedback.close_poly.comp (first.fst'.prod (snd Ps (encPair Ds Bs)).snd')
  let old := fst C F
  let new := snd C F
  have body : ComputableInPolyTime (fun p : Cfg×Feedback.State=>
      (p.2.1,(EventClosure.fastClose (p.1.1,p.1.2.1)).2,p.2.2)) (encPair C F) C :=
    new.fst'.prod ((first.comp old).snd'.prod new.snd')
  refine (optionMapWithInput (f:=fun (c : Cfg) (q : Feedback.State)=>
    (q.1,(EventClosure.fastClose (c.1,c.2.1)).2,q.2)) af body).of_enc_eq ?_
  intro c
  cases h : ModFourFeedback.close ((EventClosure.fastClose (c.1,c.2.1)).1,c.2.2) <;>
    simp only [augment,h,Option.map_none,Option.map_some]

attribute [local irreducible] SignedBalanceFeedback.solveConfig augment in
theorem solve_config_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>solveConfig k p.1 p.2)
    (encPair Ws C) O := by
  let Xc := encPair Ws C
  have body : ComputableInPolyTime (fun p : (WeightedFormula×Cfg)×Cfg=>SignedBalanceFeedback.solveConfig k p.1.1 p.2)
      (encPair Xc C) O :=
    (SignedBalanceFeedback.solve_config_poly k).comp ((fst Xc C).fst'.prod (snd Xc C))
  refine (optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) q=>SignedBalanceFeedback.solveConfig k p.1 q)
    (augment_poly.comp (snd Ws C)) (const (encOut:=O) (some false)) body).of_enc_eq ?_
  intro p
  cases h : augment p.2 <;> simp [solveConfig,Function.comp_apply,h]

theorem inspect_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>inspect k p.1 p.2) X O := by
  refine ((beq (intBin_mul' (const 2) (snd Ws I)) (SignedCliqueAccount.lower_poly.comp (fst Ws I))).ite
    ((solve_config_poly k).comp ((fst Ws I).prod (SignedCliqueConstraint.prepare_poly.comp (fst Ws I)))) (const none)).of_enc_eq ?_
  intro p
  simp [inspect,Function.comp_apply]

private theorem or_else_poly {U : Type} {enc : U ↪ List Bool} {a b : U→Option Bool}
    (left : ComputableInPolyTime a enc O) (right : ComputableInPolyTime b enc O) :
    ComputableInPolyTime (fun p=>(a p).orElse fun _=>b p) enc O := by
  refine (optionElimWithInput (body:=fun (_ : U) v=>some v) left right
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro p
  cases a p <;> rfl

theorem solve_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solve k p.1 p.2) X O := by
  let early := (inspect_poly k).comp ((MassClosure.start_poly.comp (fst Ws I)).prod (snd Ws I))
  let later := (inspect_poly k).comp (SignedCliqueClosure.core_poly.prod (snd Ws I))
  let fallback := or_else_poly later (SignedBalanceAffineFeedback.solve_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

#print axioms augment_exact
#print axioms solve_config_exact
#print axioms solve_exact
#print axioms augment_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceModFourFeedback



