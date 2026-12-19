import ResidualProbeSharedSeedPairCoverComponentBandBatchNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe

open TwinQuotient (WeightedQuery weightedWithin)

abbrev Response := Option Bool × Row

def gap (band : Band) : Nat := band.2-band.1

def midpoint (band : Band) : Nat := band.1+gap band/2

/-- Clamp the midpoint using the budgets obtained from the two bounds on the other rows. -/
def probeAt (b : Nat) (localBand others : Band) : Nat :=
  let high := min (midpoint localBand) (b-others.1)
  if others.2 ≤ b then max (b-others.2) high else high

theorem probe_inside {b : Nat} {current others : Band} (openBand : current.1 < current.2)
    (ordered : others.1 ≤ others.2) (enough : current.1+others.1 ≤ b)
    (unknown : b < current.2+others.2) :
    current.1 ≤ probeAt b current others ∧ probeAt b current others < current.2 := by
  obtain ⟨lo,hi⟩ := current
  obtain ⟨lower,upper⟩ := others
  simp only [probeAt,midpoint,gap] at *
  split <;> omega

theorem yes_halves {b : Nat} {current others : Band}
    (inside : current.1 ≤ probeAt b current others)
    (undecided : b < probeAt b current others+others.2) :
    gap (current.1,probeAt b current others) ≤ gap current/2 := by
  obtain ⟨lo,hi⟩ := current
  obtain ⟨lower,upper⟩ := others
  simp only [probeAt,midpoint,gap] at *
  by_cases fits : upper ≤ b
  · simp only [ite_eq_left fits] at *
    omega
  · simp only [ite_eq_right fits] at *
    omega

theorem no_halves {b : Nat} {current others : Band}
    (ordered : current.1 ≤ current.2)
    (undecided : probeAt b current others+others.1 < b) :
    gap (probeAt b current others+1,current.2) ≤ gap current/2 := by
  obtain ⟨lo,hi⟩ := current
  obtain ⟨lower,upper⟩ := others
  simp only [probeAt,midpoint,gap] at *
  split at undecided <;> rename_i h
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]; omega

/-- A certified answer either settles the whole query or tightens one endpoint. -/
def respond (b : Nat) (others : Band) (r : Row) (trial : Nat) : Option Bool → Response
  | none => (none,r)
  | some true =>
    if trial+others.2 ≤ b then (some true,r) else (none,(r.1,(r.2.1,trial)))
  | some false =>
    if b ≤ trial+others.1 then (some false,r) else (none,(r.1,(trial+1,r.2.2)))

private theorem within_mono {p : Input} {a b : Nat} (le : a ≤ b)
    (yes : weightedWithin (p,a)) : weightedWithin (p,b) := by
  obtain ⟨s,hit,cost⟩ := yes
  exact ⟨s,hit,cost.trans le⟩

theorem respond_graph (b : Nat) (others : Band) (r : Row) (t : Nat) (answer : Option Bool) :
    (respond b others r t answer).2.1 = r.1 := by
  cases answer with
  | none => rfl
  | some value => cases value <;> simp [respond] <;> split <;> rfl

theorem respond_certified {b trial : Nat} {others : Band} {r : Row} {w : Edges}
    {answer : Option Bool} (old : Certified (r.1,w) r.2)
    (sound : ∀ v, answer = some v → (v = true ↔ weightedWithin ((r.1,w),trial))) :
    Certified ((respond b others r trial answer).2.1,w) (respond b others r trial answer).2.2 := by
  cases answer with
  | none => exact old
  | some value =>
    have semantics := sound value rfl
    cases value
    · by_cases decisive : b ≤ trial+others.1
      · simpa [respond,decisive] using old
      · simp only [respond,ite_eq_right decisive]
        refine ⟨old.upper,fun cost feasible => ?_⟩
        by_contra! tooLow
        have found : weightedWithin ((r.1,w),trial) := within_mono (by omega) feasible
        exact Bool.false_ne_true (semantics.mpr found)
    · by_cases decisive : trial+others.2 ≤ b
      · simpa [respond,decisive] using old
      · simp only [respond,ite_eq_right decisive]
        exact ⟨semantics.mp rfl,old.lower⟩

theorem respond_decides {b trial : Nat} {others : Band} {r : Row} {g w : Edges}
    {answer : Option Bool} {v : Bool} (apart : Disjoint (vertices r.1).toFinset (vertices g).toFinset)
    (rest : Certified (g,w) others)
    (sound : ∀ a, answer = some a → (a = true ↔ weightedWithin ((r.1,w),trial)))
    (returned : (respond b others r trial answer).1 = some v) :
    v = true ↔ weightedWithin ((r.1++g,w),b) := by
  cases answer with
  | none => simp [respond] at returned
  | some value =>
    have semantics := sound value rfl
    cases value
    · by_cases decisive : b ≤ trial+others.1
      · have hv : false = v := by simpa [respond,decisive] using returned
        subst v
        constructor
        · exact False.elim ∘ Bool.false_ne_true
        · intro feasible
          obtain ⟨x,y,limit,hx,hy⟩ := (append_within apart b).mp feasible
          have lower := rest.lower y hy
          exact semantics.mpr (within_mono (by omega) hx)
      · simp [respond,decisive] at returned
    · by_cases decisive : trial+others.2 ≤ b
      · have hv : true = v := by simpa [respond,decisive] using returned
        subst v
        exact ⟨fun _ => (append_within apart b).mpr
          ⟨trial,others.2,decisive,semantics.mp rfl,rest.upper⟩,fun _ => rfl⟩
      · simp [respond,decisive] at returned

theorem respond_halves {b : Nat} {others : Band} {r : Row} {value : Bool}
    (ordered : r.2.1 ≤ r.2.2)
    (inside : r.2.1 ≤ probeAt b r.2 others)
    (pending : (respond b others r (probeAt b r.2 others) (some value)).1 = none) :
    gap (respond b others r (probeAt b r.2 others) (some value)).2.2 ≤ gap r.2/2 := by
  cases value
  · by_cases decisive : b ≤ probeAt b r.2 others+others.1
    · simp [respond,decisive] at pending
    · simpa [respond,decisive] using no_halves ordered (Nat.lt_of_not_ge decisive)
  · by_cases decisive : probeAt b r.2 others+others.2 ≤ b
    · simp [respond,decisive] at pending
    · simpa [respond,decisive] using yes_halves inside (Nat.lt_of_not_ge decisive)

/-- Subtraction recovers the other components' bounds from a single shared sum. -/
def otherBounds (total : Band) (r : Row) : Band := (total.1-r.2.1,total.2-r.2.2)

private theorem other_bounds_append (pre : List Row) (r : Row) (post : List Row) :
    otherBounds (totals (pre++r::post)) r = totals (pre++post) := by
  apply Prod.ext
  all_goals (simp [otherBounds,totals,List.map_append,List.sum_append]; omega)

theorem component_rest {rows : List Row} {w : Edges} {r : Row} (here : r ∈ rows)
    (apart : rows.Pairwise Apart) (valid : ∀ s ∈ rows, Certified (s.1,w) s.2) :
    ∃ rest : List Row, otherBounds (totals rows) r = totals rest ∧
      Certified (graphs rest,w) (totals rest) ∧
      Disjoint (vertices r.1).toFinset (vertices (graphs rest)).toFinset ∧
      ∀ b, weightedWithin ((r.1++graphs rest,w),b) ↔ weightedWithin ((graphs rows,w),b) := by
  obtain ⟨pre,post,rfl⟩ := List.mem_iff_append.mp here
  have separated := List.pairwise_append.mp apart
  have tail := List.pairwise_cons.mp separated.2.1
  have restApart : (pre++post).Pairwise Apart :=
    List.pairwise_append.mpr ⟨separated.1,tail.2,fun s hs t ht =>
      separated.2.2 s hs t (List.mem_cons_of_mem _ ht)⟩
  have restValid : ∀ s ∈ pre++post, Certified (s.1,w) s.2 := by
    intro s hs
    apply valid
    rcases List.mem_append.mp hs with front | back
    · exact List.mem_append_left _ front
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ back)
  have apartHead : ∀ s ∈ pre++post, Apart r s := by
    intro s hs
    rcases List.mem_append.mp hs with front | back
    · exact (separated.2.2 s front r (List.mem_cons_self ..)).symm
    · exact tail.1 s back
  refine ⟨pre++post,other_bounds_append pre r post,total_certified restApart restValid,
    head_apart apartHead,fun b => ?_⟩
  have same : ∀ e, e ∈ r.1++graphs (pre++post) ↔ e ∈ graphs (pre++r::post) := by
    intro e
    simp only [graphs,List.map_append,List.map_cons,List.flatten_append,List.flatten_cons,List.mem_append]
    tauto
  simp only [weightedWithin,edgeCover,same]

def inspect (cap width : Nat) (w : Edges) (b : Nat) (total : Band) (r : Row) : Response :=
  if r.2.1 < r.2.2 then
    let others := otherBounds total r
    let trial := probeAt b r.2 others
    respond b others r trial (ComponentBands.portfolio cap width ((r.1,w),trial))
  else (none,r)

theorem inspect_graph (cap width : Nat) (w : Edges) (b : Nat) (total : Band) (r : Row) :
    (inspect cap width w b total r).2.1 = r.1 := by
  unfold inspect
  split
  · exact respond_graph ..
  · rfl

theorem inspect_certified {cap width b : Nat} {w : Edges} {total : Band} {r : Row}
    (old : Certified (r.1,w) r.2) :
    Certified ((inspect cap width w b total r).2.1,w) (inspect cap width w b total r).2.2 := by
  unfold inspect
  split
  · exact respond_certified old (fun _ => ComponentBands.portfolio_exact)
  · exact old

theorem inspect_decides {cap width b : Nat} {w : Edges} {rows : List Row} {r : Row} {v : Bool}
    (here : r ∈ rows) (apart : rows.Pairwise Apart) (valid : ∀ s ∈ rows, Certified (s.1,w) s.2)
    (answer : (inspect cap width w b (totals rows) r).1 = some v) :
    v = true ↔ weightedWithin ((graphs rows,w),b) := by
  obtain ⟨rest,sum,cert,disjoint,same⟩ := component_rest here apart valid
  unfold inspect at answer
  split at answer
  · rw [sum] at answer
    exact (respond_decides disjoint cert (fun _ => ComponentBands.portfolio_exact) answer).trans (same b)
  · contradiction

theorem inspect_resolves_or_halves {cap width b : Nat} {w : Edges} {rows : List Row} {r : Row}
    {value : Bool} (here : r ∈ rows) (apart : rows.Pairwise Apart)
    (valid : ∀ s ∈ rows, Certified (s.1,w) s.2)
    (openBand : r.2.1 < r.2.2) (low : (totals rows).1 ≤ b) (high : b < (totals rows).2)
    (answer : ComponentBands.portfolio cap width
      ((r.1,w),probeAt b r.2 (otherBounds (totals rows) r)) = some value) :
    (inspect cap width w b (totals rows) r).1.isSome = true ∨
      gap (inspect cap width w b (totals rows) r).2.2 ≤ gap r.2/2 := by
  obtain ⟨rest,sum,cert,_,_⟩ := component_rest here apart valid
  have restOrder : (otherBounds (totals rows) r).1 ≤ (otherBounds (totals rows) r).2 := by
    rw [sum]
    exact cert.lower _ cert.upper
  have included : r.2.1 ≤ (totals rows).1 ∧ r.2.2 ≤ (totals rows).2 := by
    exact ⟨List.single_le_sum (fun _ _ => Nat.zero_le _) r.2.1
        (List.mem_map_of_mem (f := fun s : Row => s.2.1) here),
      List.single_le_sum (fun _ _ => Nat.zero_le _) r.2.2
        (List.mem_map_of_mem (f := fun s : Row => s.2.2) here)⟩
  have inside := probe_inside openBand restOrder (b := b) (by
    have := included.1
    unfold otherBounds
    omega) (by
    have := included.2
    unfold otherBounds
    omega)
  simp only [inspect,ite_eq_left openBand,answer]
  cases found : (respond b (otherBounds (totals rows) r) r
      (probeAt b r.2 (otherBounds (totals rows) r)) (some value)).1 with
  | none => exact .inr (respond_halves openBand.le inside.1 found)
  | some yes => exact .inl rfl

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe
