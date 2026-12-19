import ResidualProbeSharedSeedPairCoverComponentBandProbe

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe

open TwinQuotient (WeightedQuery weightedWithin)

def offers (cap width : Nat) (q : WeightedQuery) (rows : List Row) : List Response :=
  let total := totals rows
  if total.1 ≤ q.2 ∧ q.2 < total.2 then
    rows.map (inspect cap width q.1.2 q.2 total)
  else rows.map fun r => (none,r)

def updated (results : List Response) : List Row := results.map Prod.snd

theorem offers_length (cap width : Nat) (q : WeightedQuery) (rows : List Row) :
    (offers cap width q rows).length = rows.length := by
  unfold offers
  dsimp only
  split <;> simp

theorem offers_graphs (cap width : Nat) (q : WeightedQuery) (rows : List Row) :
    (updated (offers cap width q rows)).map Prod.fst = rows.map Prod.fst := by
  unfold offers
  dsimp only
  split
  · simp [updated,List.map_map,Function.comp_def,inspect_graph]
  · simp [updated,List.map_map,Function.comp_def]

theorem offers_certified {cap width : Nat} {q : WeightedQuery} {rows : List Row}
    (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2) :
    ∀ r ∈ updated (offers cap width q rows), Certified (r.1,q.1.2) r.2 := by
  intro r hr
  obtain ⟨offer,there,rfl⟩ := List.mem_map.mp hr
  unfold offers at there
  dsimp only at there
  split at there
  · obtain ⟨old,seen,rfl⟩ := List.mem_map.mp there
    exact inspect_certified (valid old seen)
  · obtain ⟨old,seen,rfl⟩ := List.mem_map.mp there
    exact valid old seen

theorem offers_decides {cap width : Nat} {q : WeightedQuery} {rows : List Row} {v : Bool}
    (apart : rows.Pairwise Apart) (valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2)
    (found : (offers cap width q rows).findSome? Prod.fst = some v) :
    v = true ↔ weightedWithin ((graphs rows,q.1.2),q.2) := by
  obtain ⟨offer,there,answer⟩ := List.exists_of_findSome?_eq_some found
  unfold offers at there
  dsimp only at there
  split at there
  · obtain ⟨r,here,rfl⟩ := List.mem_map.mp there
    exact inspect_decides here apart valid answer
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp there
    contradiction

def settle (cap : Nat) (q : WeightedQuery) (results : List Response) : Option Bool :=
  (results.findSome? Prod.fst).orElse fun _ =>
    (applyRows q (updated results)).bind (continueWith cap)

def sweep (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  settle cap q (offers cap width q (catalog cap q.1))

theorem sweep_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (answer : sweep cap width q = some v) : v = true ↔ weightedWithin q := by
  let rows := catalog cap q.1
  let results := offers cap width q rows
  have apart := catalog_apart cap q.1
  have valid : ∀ r ∈ rows, Certified (r.1,q.1.2) r.2 := fun _ => catalog_valid
  have graphEq : graphs (updated results) = graphs rows :=
    congrArg List.flatten (offers_graphs cap width q rows)
  have same : weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin q := by
    change weightedWithin ((graphs rows,q.1.2),q.2) ↔ weightedWithin ((q.1.1,q.1.2),q.2)
    simp only [weightedWithin,edgeCover,rows,catalog_edges]
  have transported : (updated results).Pairwise Apart := by
    have projected : List.Pairwise (fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset)
        ((updated results).map Prod.fst) := by
      rw [show (updated results).map Prod.fst = rows.map Prod.fst from offers_graphs cap width q rows]
      exact List.pairwise_map.mpr apart
    exact (List.pairwise_map (f := (Prod.fst : Row → Edges))).mp projected
  change settle cap q results = some v at answer
  cases found : results.findSome? Prod.fst with
  | some value =>
    have hv : value = v := by simpa [settle,found] using answer
    subst v
    exact (offers_decides apart valid found).trans same
  | none =>
    cases reduced : applyRows q (updated results) with
    | none => simp [settle,found,reduced] at answer
    | some q' =>
      have resolved : continueWith cap q' = some v := by simpa [settle,found,reduced] using answer
      have edges : ∀ e, e ∈ graphs (updated results) ↔ e ∈ q.1.1 :=
        fun e => graphEq ▸ catalog_edges cap q.1 e
      exact (continue_exact resolved).trans (apply_rows_exact transported (offers_certified valid) edges reduced)

def portfolio (cap width : Nat) (q : WeightedQuery) : Option Bool :=
  (sweep cap width q).orElse fun _ => ComponentBands.portfolio cap width q

theorem portfolio_exact {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (answer : portfolio cap width q = some v) : v = true ↔ weightedWithin q := by
  cases found : sweep cap width q with
  | none => exact ComponentBands.portfolio_exact (by simpa [portfolio,found] using answer)
  | some value =>
    have hv : value = v := by simpa [portfolio,found] using answer
    exact hv ▸ sweep_exact found

theorem portfolio_preserves {cap width : Nat} {q : WeightedQuery} {v : Bool}
    (prior : ComponentBands.portfolio cap width q = some v) : portfolio cap width q = some v := by
  cases found : sweep cap width q with
  | none => simp [portfolio,found,prior]
  | some value =>
    have hv : value = v := Bool.eq_iff_iff.mpr
      ((sweep_exact found).trans (ComponentBands.portfolio_exact prior).symm)
    simp [portfolio,found,hv]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe
