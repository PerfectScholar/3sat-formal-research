import ResidualNAEQuadraticSignedBalanceParityClosureNative
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueConstraint
import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventClosure
import ResidualColourNeighbourhoodBoundaryNAEWeightedSignedCliqueClosure

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFeedback

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (equations)
open ParityCore.SignedClique.Constraint (Models)
open ParityCore.Trace
open ParityCore.SignedClique.BalanceExchange
set_option maxHeartbeats 800000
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
    let last := EventClosure.fastClose (q.1,first.2)
    have hlast : EventClosure.Models last a↔EventClosure.Models (q.1,first.2) a := by
      rw [show last=EventClosure.fastClose (q.1,first.2) from rfl,
        EventClosure.fast_close_eq,EventClosure.close_models]
    rw [h] at fb
    change Feedback.Models q a↔Feedback.Models (first.1,c.2.2) a at fb
    change Models (last.1,last.2,q.2) a↔Models c a
    constructor
    · rintro ⟨base,dom,bal⟩
      obtain ⟨qbase,firstDom⟩ := hlast.mp ⟨base,dom⟩
      obtain ⟨firstBase,oldBal⟩ := fb.mp ⟨qbase,bal⟩
      obtain ⟨oldBase,oldDom⟩ := hfirst.mp ⟨firstBase,firstDom⟩
      exact ⟨oldBase,oldDom,oldBal⟩
    · rintro ⟨base,dom,bal⟩
      obtain ⟨firstBase,firstDom⟩ := hfirst.mpr ⟨base,dom⟩
      obtain ⟨qbase,qbal⟩ := fb.mpr ⟨firstBase,bal⟩
      obtain ⟨lastBase,lastDom⟩ := hlast.mpr ⟨qbase,firstDom⟩
      exact ⟨lastBase,lastDom,qbal⟩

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
    simp [h,optionModels] at none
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

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ps := ParityCore.encPins
private abbrev Ds := ParityCore.Trace.encDomains
private abbrev Bs := ParityCore.SignedClique.Constraint.encBalances
private abbrev C := ParityCore.SignedClique.Constraint.encConfig
private abbrev E := EventClosure.encConfig
private abbrev F := Feedback.encState
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev X := encPair Ws I
private abbrev O := encOption B

attribute [local irreducible] Feedback.close EventClosure.fastClose in
theorem process_poly : ComputableInPolyTime process C (encOption C) := by
  let inputBase := (fst Ps (encPair Ds Bs)).prod (snd Ps (encPair Ds Bs)).fst'
  let first := EventClosure.fast_close_poly.comp inputBase
  have fb : ComputableInPolyTime (fun c : Cfg=>Feedback.close ((EventClosure.fastClose (c.1,c.2.1)).1,c.2.2))
      C (encOption F) := Feedback.close_poly.comp (first.fst'.prod (snd Ps (encPair Ds Bs)).snd')
  let old := fst C F
  let new := snd C F
  let last := EventClosure.fast_close_poly.comp (new.fst'.prod (first.comp old).snd')
  have out : ComputableInPolyTime (fun p : Cfg×Feedback.State=>
    let first:=EventClosure.fastClose (p.1.1,p.1.2.1)
    let last:=EventClosure.fastClose (p.2.1,first.2)
    some (last.1,last.2,p.2.2)) (encPair C F) (encOption C) :=
    (optionSome C).comp (last.fst'.prod (last.snd'.prod new.snd'))
  have opt := optionElimWithInput (body:=fun (c : Cfg) (q : Feedback.State)=>
    let first:=EventClosure.fastClose (c.1,c.2.1)
    let last:=EventClosure.fastClose (q.1,first.2)
    some (last.1,last.2,q.2)) fb (const (encOut:=encOption C) none) out
  refine opt.of_enc_eq ?_
  intro c
  cases h : Feedback.close ((EventClosure.fastClose (c.1,c.2.1)).1,c.2.2) <;>
    simp only [process,h,Option.elim_none,Option.elim_some]

theorem solve_config_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Cfg=>solveConfig k p.1 p.2)
    (encPair Ws C) O := by
  let Xc := encPair Ws C
  let f := (fst Xc C).fst'
  let out := snd Xc C
  let base := out.fst'
  let ds := out.snd'.fst'
  let bs := out.snd'.snd'
  let empty := anyWithInput (test:=fun (_ : ParityCore.Trace.Domains) d=>d.isEmpty)
    (id' (encIn:=Ds)) ((listIsEmpty' Ps).comp (snd Ds ParityCore.Trace.encDomain))
  let terminal := (ParityEventClosure.solve_config_poly k).comp (f.prod (base.prod ds))
  let checks := (empty.comp ds).ite (const (some false))
    ((bool_not.comp (ParityCore.pins_solver_poly.comp base)).ite (const (some false))
      (((listIsEmpty' ParityCore.SignedClique.Constraint.encVertices).comp bs).ite terminal (const none)))
  have result := optionElimWithInput (body:=fun (p : WeightedFormula×Cfg) q=>
    if q.2.1.any List.isEmpty then some false else if !(XORSAT.solve (equations q.1)) then some false
    else if q.2.2.isEmpty then ParityEventClosure.solveConfig k p.1 (q.1,q.2.1) else none)
    (process_poly.comp (snd Ws C)) (const (some false)) checks
  exact result.of_enc_eq (fun p=>by cases h : process p.2 <;> simp [solveConfig,h])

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
  let fallback := or_else_poly later (SignedCliqueClosure.solve_clique_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

#print axioms process_exact
#print axioms solve_config_exact
#print axioms solve_exact
#print axioms process_poly
#print axioms solve_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.SignedBalanceFeedback



