import ResidualProbeSharedSeedPairCoverDemandIntersectionScheduledNative
import ResidualProbeSharedSeedPairCoverDemandIntersectionScreenCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order

open Function

theorem record_count (width : Nat) (st : Scope.Scopes × List Nat) :
    (Scope.names (record width st).1).length + (record width st).2.length =
      (Scope.names st.1).length + st.2.length := by
  cases picked : Scope.select width st.1 with
  | none => simp [record,picked]
  | some v =>
    let after := Scope.boundary st.1 v :: Scope.outside st.1 v
    have pivot : v ∈ Scope.names st.1 := List.mem_of_find?_eq_some picked
    have absent : v ∉ Scope.names after := by
      intro hv
      obtain ⟨r,atAfter,here⟩ := Scope.mem_names.mp hv
      rcases List.mem_cons.mp atAfter with rfl | outer
      · exact (by simpa using (List.mem_filter.mp here).2 : False)
      · have missing := (List.mem_filter.mp outer).2
        simp [here] at missing
    have every : Scope.names st.1 ⊆ v :: Scope.names after := by
      intro x hx
      by_cases same : x = v
      · exact List.mem_cons.mpr (.inl same)
      · apply List.mem_cons.mpr ∘ Or.inr
        obtain ⟨r,found,here⟩ := Scope.mem_names.mp hx
        by_cases touches : v ∈ r
        · have member : r ∈ Scope.touching st.1 v :=
            List.mem_filter.mpr ⟨found,List.contains_iff_mem.mpr touches⟩
          have boundary : x ∈ Scope.boundary st.1 v :=
            List.mem_filter.mpr ⟨Scope.mem_names.mpr ⟨r,member,here⟩,by simp [same]⟩
          exact Scope.mem_names.mpr ⟨_,List.mem_cons_self,boundary⟩
        · have outer : r ∈ Scope.outside st.1 v := List.mem_filter.mpr ⟨found,by simp [touches]⟩
          exact Scope.mem_names.mpr ⟨r,List.mem_cons_of_mem _ outer,here⟩
    have remains : Scope.names after ⊆ Scope.names st.1 := by
      have included := Scope.advance_inside width st.1
      simpa only [Scope.advance,picked,Option.elim_some] using included
    have other : v :: Scope.names after ⊆ Scope.names st.1 :=
      fun _ hx => (List.mem_cons.mp hx).elim (fun eq => eq ▸ pivot) (remains ·)
    have front : (v :: Scope.names after).Nodup := List.nodup_cons.mpr ⟨absent,List.nodup_dedup _⟩
    have back : (Scope.names st.1).Nodup := List.nodup_dedup _
    have count := Nat.le_antisymm (front.length_le_of_subset other) (back.length_le_of_subset every)
    simp only [record,picked,List.length_cons]
    change (Scope.names after).length + (st.2.length+1) = _
    simp only [List.length_cons] at count
    omega

theorem schedule_length {width : Nat} {ss : Scope.Scopes} {order : List Nat}
    (h : schedule width ss = some order) : order.length = (Scope.names ss).length := by
  have counts (n : Nat) :
      (Scope.names (trace width n ss).1).length+(trace width n ss).2.length =
        (Scope.names ss).length := by
    induction n with
    | zero => rfl
    | succ n prior =>
      rw [trace,iterate_succ_apply',← trace,record_count]
      exact prior
  let rounds := (Scope.names ss).length
  by_cases closed : (Scope.names (trace width rounds ss).1).isEmpty = true
  · have same : (trace width rounds ss).2.reverse = order := by simpa [schedule,rounds,closed] using h
    have empty := List.isEmpty_iff.mp closed
    rw [← same,List.length_reverse]
    simpa [empty] using counts rounds
  · simp [schedule,rounds,closed] at h

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open CoverSeparator (Plan Checked cacheAt remaining)
open TwinQuotient (WeightedQuery weightedWithin)

def atCut (cap width : Nat) (q : WeightedQuery) (cut : List Nat) : Option Bool :=
  (cacheAt cap q (vertices q.1.1) (activeCut q cut)).elim none (decidePlan cap width q)

theorem atCut_exact {cap width : Nat} {q : WeightedQuery} {offered : List Nat} {b : Bool}
    (h : atCut cap width q offered = some b) : b = true ↔ weightedWithin q := by
  let region := vertices q.1.1
  let cut := activeCut q offered
  have inside : cut ⊆ region := fun _ hx => List.contains_iff_mem.mp (List.mem_filter.mp hx).2
  let rest := CoverAdditive.compile cap q (remaining region cut.dedup)
  let make (fs : CoverAdditive.Factors) : Plan :=
    ((cut.dedup,CoverSeparator.retained q.1.1 region cut.dedup),fs)
  change (rest.map make).elim none (decidePlan cap width q) = some b at h
  cases parts : rest with
  | none => simp only [parts,Option.map_none,Option.elim_none,reduceCtorEq] at h
  | some fs =>
    have checked : Checked q region cut.length cap (make fs) :=
      ⟨fun _ hx => inside (List.mem_dedup.mp hx),List.nodup_dedup _,
        (List.dedup_sublist _).length_le,rfl,parts⟩
    exact decidePlan_exact checked (by simpa only [parts,Option.map_some,Option.elim_some] using h)

private abbrev N := encNat
private abbrev Ns := encList N
private abbrev Es := encList (encPair N N)
private abbrev P := encPair (encPair Ns Es) (encList (encPair Ns (encPair (encList (encPair Ns N)) N)))
private abbrev W := encPair (encPair Es Es) N

theorem atCut_poly (cap width : Nat) : ComputableInPolyTime
    (fun p : WeightedQuery × List Nat => atCut cap width p.1 p.2) (encPair W Ns) (encOption encBool) := by
  let input := encPair W Ns
  let q := fst W Ns
  let ctx := fst input N
  have active : ComputableInPolyTime (fun p : WeightedQuery × List Nat => activeCut p.1 p.2) input Ns :=
    filterWithInput (test := fun (p : WeightedQuery × List Nat) x => (vertices p.1.1.1).contains x)
      (snd W Ns) (contains (vertices_poly.comp ctx.fst'.fst'.fst') (snd input N))
  have plan := (CoverSeparator.cacheAt_poly cap).comp ((q.prod (vertices_poly.comp q.fst'.fst')).prod active)
  have answer := (decidePlan_poly cap width).comp ((fst input P).fst'.prod (snd input P))
  exact optionElimWithInput (body := fun (p : WeightedQuery × List Nat) plan =>
    decidePlan cap width p.1 plan) plan (const none) answer

namespace Examples

private def neutralGraph : Edges := [(0,7),(1,7),(0,8),(1,8),(0,9),(1,10)]

private def neutralQuery (budget : Nat) : WeightedQuery :=
  ((neutralGraph,(vertices neutralGraph).map fun v => (v,1)),budget)

private def neutralCut : List Nat := [7,8,9,10]

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

theorem neutral_selected :
    (cacheAt 1 (neutralQuery 2) (vertices neutralGraph) neutralCut).bind (fun p =>
      (selection 1 neutralGraph p).map (fun r => (r.1.map List.length,r.2.length))) =
      some (some 2,7) := by decide

theorem neutral_crosses :
    Screen.atCut 1 1 (neutralQuery 2) neutralCut = none ∧
    atCut 1 1 (neutralQuery 2) neutralCut = some true ∧
    atCut 1 1 (neutralQuery 1) neutralCut = some false := by decide

private def badFirstGraph : Edges :=
  [(0,1),(0,2),(0,3),(0,4),(1,2),(1,5),(2,3),(2,4),(3,5),(4,5)]

private def badFirstNetwork : Network :=
  badFirstGraph.map (CoverEliminate.edgeTable 0) ++
    ([5,0,1,2,3,4] : List Nat).map (fun v => ([v],[]))

theorem greedy_order_barrier :
    Scope.select 3 (Scope.erase badFirstNetwork) = some 5 ∧
    Scope.select 3 (Scope.advance 3 (Scope.erase badFirstNetwork)) = none ∧
    Order.schedule 3 (Scope.erase badFirstNetwork) = none ∧
    Order.answer 0 3 [1,3,0,2,4,5] badFirstNetwork = some true := by decide

theorem filled_five :
    let stalled := Scope.advance 3 (Scope.erase badFirstNetwork)
    (Scope.names stalled).length = 5 ∧
      (Scope.names stalled).all (fun v => (Scope.boundary stalled v).length == 4) = true := by decide

theorem replay_checks_order :
    Order.answer 0 3 [5] badFirstNetwork = none ∧
    Order.replay 0 3 [5,0,1,2,3,4] badFirstNetwork = none := by decide

end Examples
end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.SharedDemand.Intersection.Scheduled
