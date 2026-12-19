import ResidualNAEQuadraticSignedBalanceParityClosureNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueConstraint
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
open ParityCore.SignedClique.Constraint (Models)
open ParityCore.Trace
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 500000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev Cfg := ParityCore.SignedClique.Constraint.Config

def optionModels (o : Option Cfg) (a : Nat→Bool) : Prop :=
  match o with
  | none => False
  | some c => Models c a

def process (c : Cfg) : Option Cfg :=
  let first := EventClosure.fastClose (c.1,c.2.1)
  match Feedback.close (first.1,c.2.2) with
  | none => none
  | some q =>
    let last := EventClosure.fastClose (q.1,first.2)
    some (last.1,last.2,q.2)

theorem process_exact (c : Cfg) (a : Nat→Bool) : optionModels (process c) a↔Models c a := by
  let first := EventClosure.fastClose (c.1,c.2.1)
  have hfirst : EventClosure.Models first a↔EventClosure.Models (c.1,c.2.1) a := by
    rw [show first=EventClosure.fastClose (c.1,c.2.1) from rfl,EventClosure.fast_close_eq,EventClosure.close_models]
  have fb := Feedback.close_exact (first.1,c.2.2) a
  change optionModels (match Feedback.close (first.1,c.2.2) with
    | none => none
    | some q => let last:=EventClosure.fastClose (q.1,first.2)
                some (last.1,last.2,q.2)) a↔Models c a
  cases h : Feedback.close (first.1,c.2.2) with
  | none =>
    simp only [Feedback.OptionModels,h] at fb
    simp only [optionModels,false_iff]
    intro model
    have mfirst := hfirst.mpr ⟨model.1,model.2.1⟩
    exact fb.mpr ⟨mfirst.1,model.2.2⟩
  | some q =>
    have hlast := EventClosure.close_models (q.1,first.2) a
    rw [←EventClosure.fast_close_eq] at hlast
    simp only [h,Feedback.OptionModels,Feedback.Models] at fb
    simp only [Models,optionModels,EventClosure.Models] at hfirst hlast ⊢
    tauto

def solveConfig (k : Nat) (f : WeightedFormula) (c : Cfg) : Option Bool :=
  match process c with
  | none => some false
  | some out =>
    if out.2.1.any List.isEmpty then some false
    else if !(XORSAT.solve (equations out.1)) then some false
    else if out.2.2.isEmpty then ParityEventClosure.solveConfig k f (out.1,out.2.1)
    else none

theorem solve_config_exact (k : Nat) (f : WeightedFormula) (c : Cfg) (g : Good f) (b : Bool)
    (hit : solveConfig k f c=some b) :
    b=true↔∃ a,Models c a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : process c with
  | none =>
    have bf : b=false := by simpa [solveConfig,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit,_⟩
    have none := (process_exact c a).mpr fit
    simpa [h,optionModels] using none
  | some out =>
    have eq (a : Nat→Bool) : Models out a↔Models c a := by
      simpa [h,optionModels] using process_exact c a
    by_cases empty : out.2.1.any List.isEmpty=true
    · have bf : b=false := by simpa [solveConfig,h,empty] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,fit,_⟩
      obtain ⟨d,dm,e⟩ := List.any_eq_true.mp empty
      obtain ⟨p,pm,_⟩ := ((eq a).mpr fit).2.1 d dm
      rw [List.isEmpty_iff.mp e] at pm
      contradiction
    · cases live : XORSAT.solve (equations out.1) with
      | false =>
        have bf : b=false := by simpa [solveConfig,h,empty,live] using hit.symm
        subst b
        simp only [Bool.false_eq_true,false_iff]
        rintro ⟨a,fit,_⟩
        have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,((eq a).mpr fit).1⟩
        rw [live] at yes
        contradiction
      | true =>
        cases balances : out.2.2.isEmpty with
        | false => simp [solveConfig,h,empty,live,balances] at hit
        | true =>
          have answer : ParityEventClosure.solveConfig k f (out.1,out.2.1)=some b := by
            simpa [solveConfig,h,empty,live,balances] using hit
          rw [ParityEventClosure.solve_config_exact k f _ g b answer]
          apply exists_congr
          intro a
          rw [←eq a]
          simp [Models,EventClosure.Models,ParityCore.SignedClique.Constraint.HoldsBalances,List.isEmpty_iff.mp balances]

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
      (inspect k (SignedCliqueClosure.core f t) t).orElse fun _=>SignedCliqueClosure.solveClique k f t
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
      | none => exact SignedCliqueClosure.solve_clique_exact k _ _ _ (by simpa [solve,ok,early,later] using hit)
      | some c =>
        have answer : inspect k (SignedCliqueClosure.core f t) t=some b := by simpa [solve,ok,early,later] using hit
        have good := MassClosure.rounds_good SignedCliqueClosure.next_spec f t (Opposed.positions f)
        exact (inspect_exact k _ _ good _ answer).trans (SignedCliqueClosure.core_exact f t ok)
  · simp [solve,ok] at hit


#print axioms solve_exact
end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFeedback
