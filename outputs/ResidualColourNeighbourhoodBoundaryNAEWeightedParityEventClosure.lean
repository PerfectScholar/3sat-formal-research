import ResidualColourNeighbourhoodBoundaryNAEWeightedParityEventEntry
import ResidualNAEQuadraticParityCoreEventClosureFast

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction
  (Pins equations pins_hold table expand expand_model expand_satisfies)
open Closure (names_iff)
open ParityCore.Trace (Domains HoldsDomains)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

abbrev EventCfg := ParityCore.Trace.EventClosure.Config

def initialConfig (s : ParityCore.Trace.State) : EventCfg :=
  (ParityEventEntry.base s,ParityEventEntry.traceDomains s)

def transportNames (f : WeightedFormula) (ps : Pins) : List Nat :=
  names f++ParityCore.Trace.EventClosure.scope (ps,[])

theorem transport_endpoints (f : WeightedFormula) (ps : Pins) :
    ∀ p∈ps,p.1.1∈transportNames f ps ∧ p.1.2∈transportNames f ps := by
  intro p pm
  have inside : p∈ps++([] : Pins) := by simp [pm]
  have left : p.1.1∈ParityCore.Trace.EventClosure.scope (ps,[]) := by
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨p,inside,by simp⟩
  have right : p.1.2∈ParityCore.Trace.EventClosure.scope (ps,[]) := by
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨p,inside,by simp⟩
  exact ⟨List.mem_append_right _ left,List.mem_append_right _ right⟩

def wideImage (f : WeightedFormula) (ps : Pins) : WeightedFormula :=
  ParityTransport.transport (table (transportNames f ps) ps) (ParitySaturation.wide f)

theorem wide_image_exact (f : WeightedFormula) (ps : Pins) (g : Good f)
    (live : XORSAT.solve (equations ps)=true) :
    FeasibleAt (wideImage f ps) 0↔∃ a,(equations ps).Holds a ∧ cost (ParitySaturation.wide f) a=0 := by
  let ns := transportNames f ps
  let tb := table ns ps
  have nn : ∀ r∈ParitySaturation.wide f,0≤r.2 := fun r rm=>(g r (List.mem_filter.mp rm).1).2.2
  constructor
  · rintro ⟨a,paid⟩
    change cost (ParityTransport.transport tb (ParitySaturation.wide f)) a≤0 at paid
    rw [ParityTransport.transport_cost] at paid
    obtain ⟨model,fit⟩ := (XORSAT.solve_eq_true_iff _).mp live
    have yes := expand_satisfies fit (transport_endpoints f ps) a
    have low := ThresholdRelation.cost_nonnegative _ (expand tb a) nn
    exact ⟨expand tb a,yes,by omega⟩
  · rintro ⟨a,fit,paid⟩
    have agree : ∀ x∈names (ParitySaturation.wide f),expand tb a x=a x := by
      intro x xm
      obtain ⟨r,rm,h⟩ := (names_iff _ _).mp xm
      have old := (names_iff _ _).mpr ⟨r,(List.mem_filter.mp rm).1,h⟩
      exact expand_model fit (List.mem_append_left _ old)
    refine ⟨a,?_⟩
    change cost (ParityTransport.transport tb (ParitySaturation.wide f)) a≤0
    rw [ParityTransport.transport_cost,ParityTransport.cost_agree _ _ _ agree,paid]

def solveWide (k : Nat) (f : WeightedFormula) (ps : Pins) : Option Bool :=
  if XORSAT.solve (equations ps) then ParityClosure.solveParity k (wideImage f ps) 0 else some false

theorem solve_wide_exact (k : Nat) (f : WeightedFormula) (ps : Pins) (g : Good f) (b : Bool)
    (hit : solveWide k f ps=some b) :
    b=true↔∃ a,(equations ps).Holds a ∧ cost (ParitySaturation.wide f) a=0 := by
  cases h : XORSAT.solve (equations ps) with
  | false =>
    have bf : b=false := by simpa [solveWide,h] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,fit,_⟩
    have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,fit⟩
    rw [h] at yes
    contradiction
  | true =>
    have answer : ParityClosure.solveParity k (wideImage f ps) 0=some b := by simpa [solveWide,h] using hit
    exact (ParityClosure.solve_parity_exact k _ _ _ answer).trans (wide_image_exact f ps g h)

def solveConfig (k : Nat) (f : WeightedFormula) (s : EventCfg) : Option Bool :=
  if s.2.any List.isEmpty then some false
  else if !(XORSAT.solve (equations s.1)) then some false
  else if ParityEventEntry.single s.2 then solveWide k f (s.1++ParityEventEntry.heads s.2)
  else none

theorem solve_config_exact (k : Nat) (f : WeightedFormula) (s : EventCfg) (g : Good f) (b : Bool)
    (hit : solveConfig k f s=some b) :
    b=true↔∃ a,ParityCore.Trace.EventClosure.Models s a ∧ cost (ParitySaturation.wide f) a=0 := by
  by_cases empty : s.2.any List.isEmpty=true
  · have bf : b=false := by simpa [solveConfig,empty] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,⟨_,all⟩,_⟩
    obtain ⟨d,dm,e⟩ := List.any_eq_true.mp empty
    obtain ⟨p,pm,_⟩ := all d dm
    rw [List.isEmpty_iff.mp e] at pm
    contradiction
  · cases baseLive : XORSAT.solve (equations s.1) with
    | false =>
      have bf : b=false := by simpa [solveConfig,empty,baseLive] using hit.symm
      subst b
      simp only [Bool.false_eq_true,false_iff]
      rintro ⟨a,⟨fit,_⟩,_⟩
      have yes := (XORSAT.solve_eq_true_iff _).mpr ⟨a,fit⟩
      rw [baseLive] at yes
      contradiction
    | true =>
      cases one : ParityEventEntry.single s.2 with
      | false => simp [solveConfig,empty,baseLive,one] at hit
      | true =>
        have answer : solveWide k f (s.1++ParityEventEntry.heads s.2)=some b := by
          simpa [solveConfig,empty,baseLive,one] using hit
        have only : ∀ d∈s.2,d.length=1 := by simpa [ParityEventEntry.single,List.all_eq_true] using one
        rw [solve_wide_exact k f _ g b answer]
        apply exists_congr
        intro a
        rw [ParityEventEntry.append_holds,←ParityEventEntry.heads_exact a _ only]
        rfl

def inspectWith (k : Nat) (f : WeightedFormula) (t : Int) (s : ParityCore.Trace.State) : Option Bool :=
  (ParityEventEntry.inspectWith f t s).orElse fun _=>
    if 2*t=ParityEventEntry.floorOf f s then
      solveConfig k f (ParityCore.Trace.EventClosure.fastClose (initialConfig s))
    else none

def inspect (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  inspectWith k f t (ParitySaturation.trace f)

theorem inspect_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : inspect k f t=some b) : b=true↔FeasibleAt f t := by
  cases first : ParityEventEntry.inspectWith f t (ParitySaturation.trace f) with
  | some c =>
    have eq : c=b := by simpa [inspect,inspectWith,first] using hit
    have ans : ParityEventEntry.inspect f t=some b := by
      unfold ParityEventEntry.inspect
      rw [first,eq]
    exact ParityEventEntry.inspect_exact f t g b ans
  | none =>
    by_cases floor : 2*t=ParityAccount.scaledLower f
    · have ans : solveConfig k f (ParityCore.Trace.EventClosure.fastClose (initialConfig (ParitySaturation.trace f)))=some b := by
        simpa [inspect,inspectWith,first,ParityEventEntry.floor_eq,floor] using hit
      rw [solve_config_exact k f _ g b ans,ParityEventEntry.saturation_domain_exact f t g floor]
      apply exists_congr
      intro a
      rw [ParityCore.Trace.EventClosure.fast_close_eq,ParityCore.Trace.EventClosure.close_models]
      simp [ParityCore.Trace.EventClosure.Models,initialConfig,and_assoc]
    · simp [inspect,inspectWith,first,ParityEventEntry.floor_eq,floor] at hit

def solveClosed (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (inspect k (MassClosure.start f) t).orElse fun _=>
      (inspect k (ParityClosure.core f t) t).orElse fun _=>ParityEventEntry.solveEvents k f t
  else none

theorem solve_closed_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveClosed k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases early : inspect k (MassClosure.start f) t with
    | none =>
      cases h : inspect k (ParityClosure.core f t) t with
      | none => exact ParityEventEntry.solve_events_exact k _ _ _ (by simpa [solveClosed,ok,early,h] using hit)
      | some c =>
        have answer : inspect k (ParityClosure.core f t) t=some b := by simpa [solveClosed,ok,early,h] using hit
        have good := MassClosure.rounds_good ParityClosure.next_spec f t (Opposed.positions f)
        exact (inspect_exact k _ _ good _ answer).trans (ParityClosure.core_exact f t ok)
    | some c =>
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      exact (inspect_exact k _ _ (MassClosure.start_good f) _ (by simpa [solveClosed,ok,early] using hit)).trans eq
  · simp [solveClosed,ok] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev Ns := encList N
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev X := encPair Ws I
private abbrev S := ParityCore.Trace.encState
private abbrev Ps := ParityCore.encPins
private abbrev D := ParityCore.Trace.encDomain
private abbrev Ds := ParityCore.Trace.encDomains
private abbrev C := ParityCore.Trace.EventClosure.encConfig
private abbrev O := encOption B

theorem config_poly : ComputableInPolyTime initialConfig S C :=
  ParityEventEntry.base_poly.prod ParityEventEntry.trace_domains_poly

theorem transport_names_poly : ComputableInPolyTime (fun p : WeightedFormula×Pins=>transportNames p.1 p.2)
    (encPair Ws Ps) Ns := by
  let base := names_poly.comp (fst Ws Ps)
  let extra := ParityCore.Trace.EventClosure.scope_poly.comp ((snd Ws Ps).prod (const []))
  exact listAppend' base extra

theorem wide_image_poly : ComputableInPolyTime (fun p : WeightedFormula×Pins=>wideImage p.1 p.2)
    (encPair Ws Ps) Ws := by
  let tab := CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction.table_poly.comp
    (transport_names_poly.prod (snd Ws Ps))
  exact ParityTransport.transport_poly.comp (tab.prod (ParitySaturation.wide_poly.comp (fst Ws Ps)))

theorem solve_wide_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Pins=>solveWide k p.1 p.2)
    (encPair Ws Ps) O :=
  (ParityCore.pins_solver_poly.comp (snd Ws Ps)).ite
    ((ParityClosure.solve_parity_poly k).comp (wide_image_poly.prod (const 0))) (const (some false))

theorem solve_config_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×EventCfg=>solveConfig k p.1 p.2)
    (encPair Ws C) O := by
  let cfg := snd Ws C
  let base := cfg.fst'
  let ds := cfg.snd'
  let empty := anyWithInput (test:=fun (_ : Domains) d=>d.isEmpty) (id' (encIn:=Ds))
    ((listIsEmpty' Ps).comp (snd Ds D))
  let ps := listAppend' base (ParityEventEntry.heads_poly.comp ds)
  let sat := (ParityEventEntry.single_poly.comp ds).ite ((solve_wide_poly k).comp ((fst Ws C).prod ps)) (const none)
  refine ((empty.comp ds).ite (const (some false))
    ((ParityCore.pins_solver_poly.comp base).ite sat (const (some false)))).of_enc_eq ?_
  intro p
  cases h : XORSAT.solve (equations p.2.1) <;> simp [solveConfig,Function.comp_apply,h]

private theorem or_else_poly {U : Type} {enc : U ↪ List Bool} {a b : U→Option Bool}
    (left : ComputableInPolyTime a enc O) (right : ComputableInPolyTime b enc O) :
    ComputableInPolyTime (fun p=>(a p).orElse fun _=>b p) enc O := by
  refine (optionElimWithInput (body:=fun (_ : U) v=>some v) left right
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro p
  cases h : a p <;> rfl

theorem inspect_with_poly (k : Nat) : ComputableInPolyTime
    (fun p : (WeightedFormula×Int)×ParityCore.Trace.State=>inspectWith k p.1.1 p.1.2 p.2)
    (encPair X S) O := by
  let f := (fst X S).fst'
  let t := (fst X S).snd'
  let s := snd X S
  let boundary := ParityEventEntry.floor_poly.comp (f.prod s)
  let body := (solve_config_poly k).comp (f.prod (ParityCore.Trace.EventClosure.fast_close_poly.comp (config_poly.comp s)))
  let extra := (beq (intBin_mul' (const 2) t) boundary).ite body (const none)
  refine (or_else_poly ParityEventEntry.inspect_with_poly extra).of_enc_eq ?_
  intro p
  simp [inspectWith,Function.comp_apply]

theorem inspect_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>inspect k p.1 p.2) X O :=
  (inspect_with_poly k).comp (id'.prod (ParitySaturation.trace_poly.comp (fst Ws I)))

theorem solve_closed_poly (k : Nat) : ComputableInPolyTime (fun p : WeightedFormula×Int=>solveClosed k p.1 p.2) X O := by
  let early := (inspect_poly k).comp ((MassClosure.start_poly.comp (fst Ws I)).prod (snd Ws I))
  let later := (inspect_poly k).comp (ParityClosure.core_poly.prod (snd Ws I))
  let fallback := or_else_poly later (ParityEventEntry.solve_events_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

#print axioms wide_image_exact
#print axioms solve_wide_exact
#print axioms solve_config_exact
#print axioms inspect_exact
#print axioms solve_closed_exact
#print axioms solve_closed_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventClosure
