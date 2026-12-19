import ResidualProbeSharedSeedPairCoverEliminateOrder
import ResidualProbeSharedSeedPairCoverDemandIntersectionScreen
import ResidualProbeSharedSeedPairCoverDemandIntersectionSearch

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled

open Cslib.Logic.PL Cslib.Complexity
open CoverSeparator (Plan Checked)
open CoverEliminate.Scope (Scopes erase ready)
open TwinQuotient (WeightedQuery weightedWithin)

abbrev Selection := Option (List Nat) × List Nat

def eligible (keys : List Requirement) (common : List Nat) : Bool :=
  decide (2 ≤ common.length ∧ 2 ≤ participantCount keys common)

theorem eligible_of_profitable {keys : List Requirement} {common : List Nat}
    (yes : profitable keys common = true) : eligible keys common = true := by
  have counts := (savings_iff common.length (participantCount keys common)).mp (of_decide_eq_true yes)
  exact decide_eq_true ⟨counts.1,counts.2.1⟩

theorem eligible_count {keys : List Requirement} {common : List Nat} (simple : common.Nodup)
    (distinct : ∀ r ∈ keys, r.2.Nodup) (yes : eligible keys common = true) :
    (coverEdges keys common).length + (arrows keys common).length ≤ (obligations keys).length := by
  have ⟨hm,hk⟩ : 2 ≤ common.length ∧ 2 ≤ participantCount keys common := of_decide_eq_true yes
  have product : common.length + participantCount keys common ≤ common.length * participantCount keys common := by
    generalize common.length = m at hm ⊢
    generalize participantCount keys common = k at hk ⊢
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le hm
    obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hk
    nlinarith [Nat.zero_le (x*y)]
  have totals := total_removed simple distinct
  rw [arrows_length]
  omega

def offer (width : Nat) (fixed : Scopes) (retained : Edges) (keys : List Requirement) (s : List Nat) :
    Option Selection :=
  if eligible keys s then
    (Order.schedule width (Screen.intersectionFrom fixed retained keys s)).map (fun pivots => (some s,pivots))
  else none

def choose (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  let keys := requirements g p
  let fixed := Screen.cutScopes p ++ Screen.componentScopes g p
  let retained := p.1.2.map taggedEdge
  (candidates keys).findSome? (offer width fixed retained keys)

theorem choose_unfold (width : Nat) (g : Edges) (p : Plan) :
    choose width g p = (candidates (requirements g p)).findSome? (fun s =>
      if eligible (requirements g p) s then
        (Order.schedule width (Screen.intersectionScopes g p s)).map (fun pivots => (some s,pivots))
      else none) := rfl

theorem choose_info {width : Nat} {g : Edges} {p : Plan} {selection : Selection}
    (picked : choose width g p = some selection) :
    ∃ s ∈ candidates (requirements g p),
      selection.1 = some s ∧ eligible (requirements g p) s = true ∧
      Order.schedule width (Screen.intersectionScopes g p s) = some selection.2 := by
  rw [choose_unfold] at picked
  obtain ⟨s,hs,found⟩ := List.exists_of_findSome?_eq_some picked
  split at found <;> rename_i fit
  · cases h : Order.schedule width (Screen.intersectionScopes g p s) with
    | none => simp [h] at found
    | some pivots =>
      have eq : (some s,pivots) = selection := by simpa [h] using found
      subst selection
      exact ⟨s,hs,rfl,fit,h⟩
  · contradiction

theorem choose_miss {width : Nat} {g : Edges} {p : Plan} (missed : choose width g p = none)
    {s : List Nat} (inList : s ∈ candidates (requirements g p))
    (allowed : eligible (requirements g p) s = true) :
    Order.schedule width (Screen.intersectionScopes g p s) = none := by
  have empty := List.findSome?_eq_none_iff.mp ((choose_unfold width g p) ▸ missed) s inList
  simpa [allowed] using empty

def selection (width : Nat) (g : Edges) (p : Plan) : Option Selection :=
  (choose width g p).orElse fun _ =>
    (Order.schedule width (Screen.plainScopes g p)).map (fun pivots => (none,pivots))

def selectedScopes (g : Edges) (p : Plan) (s : Option (List Nat)) : Scopes :=
  s.elim (Screen.plainScopes g p) (Screen.intersectionScopes g p)

theorem selection_schedule {width : Nat} {g : Edges} {p : Plan} {chosen : Selection}
    (found : selection width g p = some chosen) :
    Order.schedule width (selectedScopes g p chosen.1) = some chosen.2 := by
  cases cached : choose width g p with
  | some r =>
    have same : r = chosen := by simpa [selection,cached] using found
    subst chosen
    obtain ⟨s,_,kind,_,order⟩ := choose_info cached
    simpa only [selectedScopes,kind,Option.elim_some] using order
  | none =>
    cases base : Order.schedule width (Screen.plainScopes g p) with
    | none => simp [selection,cached,base] at found
    | some order =>
      have same : ((none : Option (List Nat)),order) = chosen := by simpa [selection,cached,base] using found
      subst chosen
      exact base

def tables (cap : Nat) (q : WeightedQuery) (p : Plan) (selected : Option (List Nat)) : Network :=
  match selected with
  | none => SharedDemand.costTables cap q p
  | some s => withIntersection cap q p s

theorem tables_scope (cap : Nat) (q : WeightedQuery) (p : Plan) (c : Option (List Nat)) :
    erase (tables cap q p c) = selectedScopes q.1.1 p c := by
  cases c with
  | none => exact Screen.plain_erase cap q p
  | some s => exact Screen.intersection_erase cap q p s

theorem tables_budget (cap : Nat) (q : WeightedQuery) (p : Plan) (c : Option (List Nat)) :
    Within q.2 (tables cap q p c) ↔ Within q.2 (SharedDemand.costTables cap q p) := by
  cases c with
  | none => rfl
  | some s => exact intersection_exact cap q p s

def decidePlan (cap width : Nat) (q : WeightedQuery) (p : Plan) : Option Bool :=
  (selection width q.1.1 p).bind (fun c => Order.answer q.2 width c.2 (tables cap q p c.1))

theorem chosen_completes (cap width : Nat) (q : WeightedQuery) (p : Plan) {c : Selection}
    (picked : selection width q.1.1 p = some c) :
    ∃ b, decidePlan cap width q p = some b := by
  have order := selection_schedule picked
  have shape := tables_scope cap q p c.1
  have replay := Order.answer_schedule (limit := q.2) shape order
  have readyNow := Order.schedule_available order
  obtain ⟨b,hb⟩ := (Scope.ready_some q.2 width (tables cap q p c.1)).mp (shape.symm ▸ readyNow)
  exact ⟨b,by simpa only [decidePlan,picked,Option.bind_some,replay] using hb⟩

theorem decidePlan_exact {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (h : decidePlan cap width q p = some b) : b = true ↔ weightedWithin q := by
  cases route : selection width q.1.1 p with
  | none => simp [decidePlan,route] at h
  | some c =>
    have found : Order.answer q.2 width c.2 (tables cap q p c.1) = some b := by
      simpa only [decidePlan,route,Option.bind_some] using h
    exact (Order.answer_exact found).trans ((tables_budget cap q p c.1).trans
      ((tables_exact plan).trans (plan_exact plan)))

private theorem missed_earlier {width : Nat} {g : Edges} {p : Plan} (miss : selection width g p = none) :
    Screen.representation width g p = none := by
  cases searched : choose width g p with
  | some c => simp [selection,searched] at miss
  | none =>
    have noBase : Order.schedule width (Screen.plainScopes g p) = none := by
      simpa [selection,searched,Option.map_eq_none_iff] using miss
    apply Screen.representation_none.mpr
    refine ⟨Screen.chooseReady_none.mpr (fun s hs good => ?_),?_⟩
    · have no := choose_miss searched hs (eligible_of_profitable good)
      rw [← Order.schedule_ready,no]
      rfl
    · rw [← Order.schedule_ready,noBase]
      rfl

theorem preserves_previous {cap width regionWidth : Nat} {q : WeightedQuery} {p : Plan} {b : Bool}
    (plan : Checked q (vertices q.1.1) regionWidth cap p)
    (old : Screen.decidePlan cap width q p = some b) :
    decidePlan cap width q p = some b := by
  cases selected : selection width q.1.1 p with
  | none =>
    have rep := missed_earlier selected
    simp [Screen.decidePlan,rep] at old
  | some c =>
    obtain ⟨b',new⟩ := chosen_completes cap width q p selected
    have eq : b' = b := Bool.eq_iff_iff.mpr ((decidePlan_exact plan new).trans
      (Screen.decidePlan_exact plan old).symm)
    rwa [eq] at new

def run (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (SharedDemand.build cap q).elim none (decidePlan cap width q)

theorem run_exact {cap width : Nat} {q : WeightedQuery} {b : Bool}
    (h : run cap width q = some b) : b = true ↔ weightedWithin q := by
  cases built : SharedDemand.build cap q with
  | none => simp [run,built] at h
  | some p =>
    exact decidePlan_exact (SharedDemand.build_checked built)
      (by simpa only [run,built,Option.elim_some] using h)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled
