import ResidualProbeSharedSeedPairCoverEliminateScope
import ResidualProbeSharedSeedPairCoverDemandIntersectionPlan

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen

open Cslib.Logic.PL Cslib.Complexity
open CoverSeparator (Plan Checked)
open TwinQuotient (WeightedQuery weightedWithin)
open CoverEliminate.Scope (Scopes erase ready)

def cutScopes (p : Plan) : Scopes := p.1.1.map (fun x => [original x])

def edgeScopes (g : Edges) : Scopes := g.map (fun e => [e.1,e.2].dedup)

def componentScopes (g : Edges) (p : Plan) : Scopes :=
  p.2.map (fun f => wireScope (wire g p.1.1 (requirements g p) f))

def plainScopes (g : Edges) (p : Plan) : Scopes :=
  cutScopes p ++ edgeScopes (hardEdges (requirements g p) p) ++ componentScopes g p

def intersectionFrom (fixed : Scopes) (retained : Edges) (keys : List Requirement) (s : List Nat) : Scopes :=
  fixed ++ edgeScopes (retained ++ coverEdges keys s) ++ edgeScopes (arrows keys s)

def intersectionScopes (g : Edges) (p : Plan) (s : List Nat) : Scopes :=
  intersectionFrom (cutScopes p ++ componentScopes g p) (p.1.2.map taggedEdge) (requirements g p) s

theorem plain_erase (cap : Nat) (q : WeightedQuery) (p : Plan) :
    erase (SharedDemand.costTables cap q p) = plainScopes q.1.1 p := by
  simp [erase,SharedDemand.costTables,plainScopes,cutScopes,edgeScopes,componentScopes,List.map_map,
    Function.comp_def,cutTable,CoverEliminate.edgeTable,wiredTable,CoverEliminate.tableOf]

theorem intersection_erase (cap : Nat) (q : WeightedQuery) (p : Plan) (s : List Nat) :
    erase (withIntersection cap q p s) = intersectionScopes q.1.1 p s := by
  simp [erase,withIntersection,intersectionScopes,intersectionFrom,cuts,components,coverPart,cutScopes,edgeScopes,
    componentScopes,List.map_map,Function.comp_def,cutTable,CoverEliminate.edgeTable,implyTable,
    wiredTable,CoverEliminate.tableOf]

def suitable (width : Nat) (g : Edges) (p : Plan) (s : List Nat) : Bool :=
  profitable (requirements g p) s && ready width (intersectionScopes g p s)

def chooseReady (width : Nat) (g : Edges) (p : Plan) : Option (List Nat) :=
  let keys := requirements g p
  let fixed := cutScopes p ++ componentScopes g p
  let retained := p.1.2.map taggedEdge
  (candidates keys).find? fun s => profitable keys s && ready width (intersectionFrom fixed retained keys s)

theorem chooseReady_unfold (width : Nat) (g : Edges) (p : Plan) :
    chooseReady width g p = (candidates (requirements g p)).find? (suitable width g p) := rfl

theorem chooseReady_some {width : Nat} {g : Edges} {p : Plan} {s : List Nat}
    (found : chooseReady width g p = some s) :
    s ∈ candidates (requirements g p) ∧ profitable (requirements g p) s = true ∧
      ready width (intersectionScopes g p s) = true :=
  ⟨List.mem_of_find?_eq_some found,Bool.and_eq_true_iff.mp (List.find?_some (p := suitable width g p) found)⟩

theorem chooseReady_none {width : Nat} {g : Edges} {p : Plan} :
    chooseReady width g p = none ↔ ∀ s ∈ candidates (requirements g p),
      profitable (requirements g p) s = true → ready width (intersectionScopes g p s) = false := by
  rw [chooseReady_unfold,List.find?_eq_none]
  constructor
  · intro no s hs profit
    apply Bool.eq_false_iff.mpr
    intro can
    exact no s hs (Bool.and_eq_true_iff.mpr ⟨profit,can⟩)
  · intro no s hs on
    obtain ⟨profit,can⟩ := Bool.and_eq_true_iff.mp on
    exact Bool.false_ne_true ((no s hs profit).symm.trans can)

def representation (width : Nat) (g : Edges) (p : Plan) : Option (Option (List Nat)) :=
  match chooseReady width g p with
  | some s => some (some s)
  | none => if ready width (plainScopes g p) then some none else none

theorem representation_none {width : Nat} {g : Edges} {p : Plan} :
    representation width g p = none ↔
     chooseReady width g p = none ∧ ready width (plainScopes g p) = false := by
  cases found : chooseReady width g p <;> cases can : ready width (plainScopes g p) <;>
    simp [representation,found,can]

def decidePlan (cap width : Nat) (q : WeightedQuery) (p : Plan) : Option Bool :=
  match representation width q.1.1 p with
  | none => none
  | some none => CoverEliminate.decideWithin width q.2 (SharedDemand.costTables cap q p)
  | some (some s) => CoverEliminate.decideWithin width q.2 (withIntersection cap q p s)

theorem decidePlan_available (cap width : Nat) (q : WeightedQuery) (p : Plan) :
    (decidePlan cap width q p).isSome = (representation width q.1.1 p).isSome := by
  cases found : chooseReady width q.1.1 p with
  | none =>
    cases can : ready width (plainScopes q.1.1 p)
    · simp [decidePlan,representation,found,can]
    · have yes := (Scope.ready_exact q.2 width (SharedDemand.costTables cap q p)).symm
      rw [plain_erase,can] at yes
      simp [decidePlan,representation,found,can,yes]
  | some s =>
    have can := (chooseReady_some found).2.2
    have yes := (Scope.ready_exact q.2 width (withIntersection cap q p s)).symm
    rw [intersection_erase,can] at yes
    simp [decidePlan,representation,found,yes]

theorem decidePlan_budget {cap width : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (answer : decidePlan cap width q p = some b) :
    b = true ↔ CoverEliminate.Within q.2 (SharedDemand.costTables cap q p) := by
  cases shape : representation width q.1.1 p with
  | none => simp [decidePlan,shape] at answer
  | some chosen =>
    cases chosen with
    | none => exact CoverEliminate.decideWithin_exact (by simpa only [decidePlan,shape] using answer)
    | some s =>
      have decided : CoverEliminate.decideWithin width q.2 (withIntersection cap q p s) = some b :=
        by simpa only [decidePlan,shape] using answer
      exact (CoverEliminate.decideWithin_exact decided).trans (intersection_exact cap q p s)

theorem decidePlan_exact {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p) (h : decidePlan cap width q p = some b) :
    b = true ↔ weightedWithin q :=
  (decidePlan_budget h).trans ((tables_exact plan).trans (plan_exact plan))

private theorem successful_old {cap width : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (found : Intersection.decidePlan cap width q p = some b) :
    representation width q.1.1 p ≠ none := by
  intro no
  obtain ⟨miss,notReady⟩ := representation_none.mp no
  have noBase : CoverEliminate.decideWithin width q.2 (SharedDemand.costTables cap q p) = none :=
    (Scope.ready_none q.2 width _).mp ((plain_erase cap q p).symm ▸ notReady)
  cases trial : choose (requirements q.1.1 p) with
  | none => simp [Intersection.decidePlan,trial,noBase] at found
  | some s =>
    have listed := List.mem_of_find?_eq_some trial
    have good := List.find?_some (p := profitable (requirements q.1.1 p)) trial
    have excluded := chooseReady_none.mp miss s listed good
    have noNew : CoverEliminate.decideWithin width q.2 (withIntersection cap q p s) = none :=
      (Scope.ready_none q.2 width _).mp ((intersection_erase cap q p s).symm ▸ excluded)
    simp [Intersection.decidePlan,trial,noNew,noBase] at found

theorem preserves_previous {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (found : Intersection.decidePlan cap width q p = some b) : decidePlan cap width q p = some b := by
  cases newAnswer : decidePlan cap width q p with
  | none =>
    have empty := decidePlan_available cap width q p
    rw [newAnswer] at empty
    have no : representation width q.1.1 p = none := by
      cases h : representation width q.1.1 p with
      | none => rfl
      | some _ => simp [h] at empty
    exact (successful_old found no).elim
  | some b' =>
    exact congrArg some (Bool.eq_iff_iff.mpr ((decidePlan_exact plan newAnswer).trans
      (Intersection.decidePlan_exact plan found).symm))

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (SharedDemand.build cap q).elim none (decidePlan cap width q)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : run cap width q = some b) : b = true ↔ weightedWithin q := by
  cases built : SharedDemand.build cap q with
  | none => simp [run,built] at h
  | some p =>
    exact decidePlan_exact (SharedDemand.build_checked built)
      (by simpa only [run,built,Option.elim_some] using h)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Screen
