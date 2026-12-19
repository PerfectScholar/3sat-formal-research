import ResidualColourNeighbourhoodBoundaryNAEWeightedParitySaturation
import ResidualNAEQuadraticParityCoreEventDomains

namespace CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventEntry

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CanonicalResidual.NAE.QuadraticStar.Batch
open CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Contraction (Pins equations pins_hold)
open ParityCore.Trace (Domains HoldsDomains)

set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
attribute [local irreducible] ComputableInPolyTime

def base (s : ParityCore.Trace.State) : Pins := s.1.2.map Prod.fst

def traceDomains (s : ParityCore.Trace.State) : Domains := ParityCore.Trace.domains s.2

def floorOf (f : WeightedFormula) (s : ParityCore.Trace.State) : Int := 2*debit f+s.1.1

theorem trace_account (f : WeightedFormula) :
    (ParitySaturation.trace f).1=ParityAccount.account f :=
  ParityCore.Trace.run_account _

theorem floor_eq (f : WeightedFormula) :
    floorOf f (ParitySaturation.trace f)=ParityAccount.scaledLower f := by
  unfold floorOf ParityAccount.scaledLower
  rw [trace_account]

theorem saturation_domain_exact (f : WeightedFormula) (t : Int) (g : Good f)
    (atFloor : 2*t=ParityAccount.scaledLower f) :
    FeasibleAt f t↔∃ a,(equations (base (ParitySaturation.trace f))).Holds a ∧
      HoldsDomains a (traceDomains (ParitySaturation.trace f)) ∧ cost (ParitySaturation.wide f) a=0 := by
  rw [ParitySaturation.saturation_exact f t g atFloor]
  have valid : ParityCore.valid (ParityAccount.account f).2 :=
    ParityCore.Trace.assess_valid _ (ParityCore.initial_valid (TriangleLower.couplings f))
  have residual (a : Nat→Bool) : ParityCore.cost (ParityCore.badPin a) (ParityAccount.account f).2=0↔
      (equations (base (ParitySaturation.trace f))).Holds a := by
    unfold base
    rw [trace_account]
    exact ParityCore.Trace.residual_zero_iff a _ valid
  exact exists_congr (fun a=>(and_congr (residual a)
    (and_congr (ParityCore.Trace.domains_exact a _) Iff.rfl)))

def heads (ds : Domains) : Pins := ds.flatMap (fun d=>d.headD [])

theorem heads_exact (a : Nat→Bool) (ds : Domains) (one : ∀ d∈ds,d.length=1) :
    HoldsDomains a ds↔(equations (heads ds)).Holds a := by
  constructor
  · intro all
    apply (pins_hold _ _).mpr
    intro x xm
    obtain ⟨d,dm,used⟩ := List.mem_flatMap.mp xm
    obtain ⟨p,e⟩ := List.length_eq_one_iff.mp (one d dm)
    obtain ⟨q,qm,fit⟩ := all d dm
    rw [e] at qm
    have eq := List.mem_singleton.mp qm
    subst q
    exact (pins_hold _ _).mp fit x (by simpa [e] using used)
  · intro fit d dm
    obtain ⟨p,e⟩ := List.length_eq_one_iff.mp (one d dm)
    refine ⟨p,by simp [e],(pins_hold _ _).mpr ?_⟩
    intro x xm
    exact (pins_hold _ _).mp fit x (List.mem_flatMap.mpr ⟨d,dm,by simpa [e] using xm⟩)

theorem append_holds (a : Nat→Bool) (p q : Pins) :
    (equations (p++q)).Holds a↔(equations p).Holds a∧(equations q).Holds a := by
  simp only [pins_hold,List.forall_mem_append]

def single (ds : Domains) : Bool := ds.all (fun d=>d.length==1)

def terminal (f : WeightedFormula) (s : ParityCore.Trace.State) : Bool :=
  single (traceDomains s) && (ParitySaturation.wide f).isEmpty

theorem terminal_exact (f : WeightedFormula) (t : Int) (g : Good f)
    (atFloor : 2*t=ParityAccount.scaledLower f)
    (ready : terminal f (ParitySaturation.trace f)=true) :
    XORSAT.solve (equations (base (ParitySaturation.trace f)++heads (traceDomains (ParitySaturation.trace f))))=true
      ↔ FeasibleAt f t := by
  have tests := Bool.and_eq_true_iff.mp ready
  have one : ∀ d∈traceDomains (ParitySaturation.trace f),d.length=1 := by
    simpa [single,List.all_eq_true] using tests.1
  have empty : ParitySaturation.wide f=[] := List.isEmpty_iff.mp tests.2
  rw [XORSAT.solve_eq_true_iff,saturation_domain_exact f t g atFloor]
  apply exists_congr
  intro a
  rw [append_holds,←heads_exact a _ one]
  simp [empty,cost]

def inspectWith (f : WeightedFormula) (t : Int) (s : ParityCore.Trace.State) : Option Bool :=
  let boundary := floorOf f s
  if 2*t<boundary then some false
  else if 2*t=boundary then
    if ParityCore.Trace.pairwise (base s) (traceDomains s) then
      if terminal f s then some (XORSAT.solve (equations (base s++heads (traceDomains s))))
      else none
    else some false
  else none

def inspect (f : WeightedFormula) (t : Int) : Option Bool :=
  inspectWith f t (ParitySaturation.trace f)

theorem inspect_exact (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : inspect f t=some b) : b=true↔FeasibleAt f t := by
  unfold inspect inspectWith at hit
  rw [floor_eq] at hit
  by_cases low : 2*t<ParityAccount.scaledLower f
  · have bf : b=false := by simpa [low] using hit.symm
    subst b
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨a,paid⟩
    have bound := ParityAccount.lower_bound f a g
    omega
  · by_cases atFloor : 2*t=ParityAccount.scaledLower f
    · cases pair : ParityCore.Trace.pairwise (base (ParitySaturation.trace f)) (traceDomains (ParitySaturation.trace f)) with
      | false =>
        have bf : b=false := by simpa [low,atFloor,pair] using hit.symm
        subst b
        simp only [Bool.false_eq_true,false_iff]
        intro feasible
        obtain ⟨a,baseFit,all,_⟩ := (saturation_domain_exact f t g atFloor).mp feasible
        have yes := ParityCore.Trace.pairwise_necessary a _ _ baseFit all
        rw [pair] at yes
        contradiction
      | true =>
        cases ready : terminal f (ParitySaturation.trace f) with
        | false => simp [atFloor,pair,ready] at hit
        | true =>
          have eq : b=XORSAT.solve (equations (base (ParitySaturation.trace f)++heads (traceDomains (ParitySaturation.trace f)))) := by
            simpa [low,atFloor,pair,ready] using hit.symm
          rw [eq]
          exact terminal_exact f t g atFloor ready
    · simp [low,atFloor] at hit

def closeAnswer (k : Nat) (g : WeightedFormula) (t : Int) : Option Bool :=
  (inspect g t).orElse fun _=>ParityClosure.finish k g t

def solveEvents (k : Nat) (f : WeightedFormula) (t : Int) : Option Bool :=
  if valid f then
    (inspect (MassClosure.start f) t).orElse fun _=>
      (closeAnswer k (ParityClosure.core f t) t).orElse fun _=>TriangleClosure.solveTriangle k f t
  else none

theorem close_answer_exact (k : Nat) (f : WeightedFormula) (t : Int) (g : Good f) (b : Bool)
    (hit : closeAnswer k f t=some b) : b=true↔FeasibleAt f t := by
  cases h : inspect f t with
  | none => exact ParityClosure.finish_exact k f t g b (by simpa [closeAnswer,h] using hit)
  | some c => exact inspect_exact f t g b (by simpa [closeAnswer,h] using hit)

theorem solve_events_exact (k : Nat) (f : WeightedFormula) (t : Int) (b : Bool)
    (hit : solveEvents k f t=some b) : b=true↔FeasibleAt f t := by
  by_cases ok : valid f=true
  · cases early : inspect (MassClosure.start f) t with
    | none =>
      cases h : closeAnswer k (ParityClosure.core f t) t with
      | none => exact TriangleClosure.solve_triangle_exact k _ _ _ (by simpa [solveEvents,ok,early,h] using hit)
      | some c =>
        have answer : closeAnswer k (ParityClosure.core f t) t=some b := by
          simpa [solveEvents,ok,early,h] using hit
        have good := MassClosure.rounds_good ParityClosure.next_spec f t (Opposed.positions f)
        exact (close_answer_exact k _ _ good _ answer).trans (ParityClosure.core_exact f t ok)
    | some c =>
      have eq : FeasibleAt (MassClosure.start f) t↔FeasibleAt f t := by
        simpa only [MassClosure.start,ok,ite_true] using MassClosure.normalize_exact f t
      exact (inspect_exact _ _ (MassClosure.start_good f) _ (by simpa [solveEvents,ok,early] using hit)).trans eq
  · simp [solveEvents,ok] at hit

private abbrev N := encNat
private abbrev I := encIntBin
private abbrev B := encBool
private abbrev W := encPair (encClause N) I
private abbrev Ws := encList W
private abbrev X := encPair Ws I
private abbrev S := ParityCore.Trace.encState
private abbrev A := ParityCore.encAccount
private abbrev Ps := ParityCore.encPins
private abbrev D := ParityCore.Trace.encDomain
private abbrev Ds := ParityCore.Trace.encDomains
private abbrev Es := ParityCore.Trace.encEvents
private abbrev O := encOption B

theorem base_poly : ComputableInPolyTime base S Ps :=
  (map (fst ParityCore.encPin N)).comp ((fst A Es).snd')

theorem trace_domains_poly : ComputableInPolyTime traceDomains S Ds :=
  ParityCore.Trace.domains_poly.comp (snd A Es)

theorem floor_poly : ComputableInPolyTime (fun p : WeightedFormula×ParityCore.Trace.State=>floorOf p.1 p.2)
    (encPair Ws S) I :=
  intBin_add' (intBin_mul' (const 2) (debit_poly.comp (fst Ws S)))
    (intBin_natCast.comp ((snd Ws S).fst'.fst'))

theorem heads_poly : ComputableInPolyTime heads Ds Ps :=
  flatMapWithInput (f:=fun (_ : Domains) (d : ParityCore.Trace.Domain)=>d.headD []) id'
    ((headD (encA:=Ps) []).comp (snd Ds D))

theorem single_poly : ComputableInPolyTime single Ds B :=
  allWithInput (test:=fun (_ : Domains) (d : ParityCore.Trace.Domain)=>d.length==1) (id' (encIn:=Ds))
    (beq ((length_list_binary Ps).comp (snd Ds D)) (const 1))

theorem terminal_poly : ComputableInPolyTime (fun p : WeightedFormula×ParityCore.Trace.State=>terminal p.1 p.2)
    (encPair Ws S) B :=
  bool_and' (single_poly.comp (trace_domains_poly.comp (snd Ws S)))
    ((listIsEmpty' W).comp (ParitySaturation.wide_poly.comp (fst Ws S)))

theorem inspect_with_poly : ComputableInPolyTime
    (fun p : (WeightedFormula×Int)×ParityCore.Trace.State=>inspectWith p.1.1 p.1.2 p.2) (encPair X S) O := by
  let f := (fst X S).fst'
  let t := (fst X S).snd'
  let s := snd X S
  let bd := floor_poly.comp (f.prod s)
  let twice := intBin_mul' (const 2) t
  let b := base_poly.comp s
  let ds := trace_domains_poly.comp s
  let pair := ParityCore.Trace.pairwise_poly.comp (b.prod ds)
  let answer := (optionSome B).comp (ParityCore.pins_solver_poly.comp (listAppend' b (heads_poly.comp ds)))
  let ready := (terminal_poly.comp (f.prod s)).ite answer (const none)
  let saturated := (beq twice bd).ite (pair.ite ready (const (some false))) (const none)
  refine ((intBin_lt' twice bd).ite (const (some false)) saturated).of_enc_eq ?_
  intro p
  simp [inspectWith,Function.comp_apply]

theorem inspect_poly : ComputableInPolyTime (fun p : WeightedFormula×Int=>inspect p.1 p.2) X O :=
  inspect_with_poly.comp (id'.prod (ParitySaturation.trace_poly.comp (fst Ws I)))

private theorem or_else_poly {U : Type} {enc : U ↪ List Bool} {a b : U→Option Bool}
    (left : ComputableInPolyTime a enc O) (right : ComputableInPolyTime b enc O) :
    ComputableInPolyTime (fun p=> (a p).orElse fun _=>b p) enc O := by
  refine (optionElimWithInput (body:=fun (_ : U) v=>some v) left right
    ((optionSome B).comp (snd enc B))).of_enc_eq ?_
  intro p
  cases h : a p <;> rfl

theorem close_answer_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>closeAnswer k p.1 p.2) X O :=
  or_else_poly inspect_poly (ParityClosure.finish_poly k)

theorem solve_events_poly (k : Nat) : ComputableInPolyTime
    (fun p : WeightedFormula×Int=>solveEvents k p.1 p.2) X O := by
  let early := inspect_poly.comp ((MassClosure.start_poly.comp (fst Ws I)).prod (snd Ws I))
  let closed := (close_answer_poly k).comp (ParityClosure.core_poly.prod (snd Ws I))
  let fallback := or_else_poly closed (TriangleClosure.solve_triangle_poly k)
  exact (valid_poly.comp (fst Ws I)).ite (or_else_poly early fallback) (const none)

#print axioms saturation_domain_exact
#print axioms terminal_exact
#print axioms inspect_exact
#print axioms solve_events_exact
#print axioms inspect_poly
#print axioms solve_events_poly

end CanonicalResidual.NAE.LowOccurrence.Weighted.Triple.Nonnegative.Relative.General.ParityEventEntry
