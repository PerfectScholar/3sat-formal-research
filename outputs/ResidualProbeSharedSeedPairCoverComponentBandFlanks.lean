import ResidualProbeSharedSeedPairCoverComponentBandRepeatRun

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks

open TwinQuotient (WeightedQuery weightedWithin)

abbrev Oracle := WeightedQuery → Option Bool
abbrev Trial := Nat × Bool

def Sound (oracle : Oracle) : Prop :=
  ∀ q v, oracle q = some v → (v = true ↔ weightedWithin q)

def positions (band : Band) : Band :=
  let third := gap band/3
  (band.1+third,band.2-1-third)

theorem positions_inside {band : Band} (openBand : band.1 < band.2) :
    band.1 ≤ (positions band).1 ∧ (positions band).1 ≤ (positions band).2 ∧
      (positions band).2 < band.2 := by
  unfold positions gap
  dsimp only
  omega

/-- Do not ask the known silent question again. -/
def tryAt (oracle : Oracle) (p : Input) (skip t : Nat) : Option Trial :=
  if t = skip then none else (oracle (p,t)).map (t,·)

def pick (oracle : Oracle) (p : Input) (skip : Nat) (band : Band) : Option Trial :=
  let probes := positions band
  (tryAt oracle p skip probes.1).orElse fun _ =>
    if probes.2 = probes.1 then none else tryAt oracle p skip probes.2

private theorem tryAt_reply {oracle : Oracle} {p : Input} {skip t z : Nat} {v : Bool}
    (reply : tryAt oracle p skip t = some (z,v)) : t = z ∧ z ≠ skip ∧ oracle (p,z) = some v := by
  by_cases same : t = skip
  · simp [tryAt,same] at reply
  · cases found : oracle (p,t) with
    | none => simp [tryAt,same,found] at reply
    | some b =>
      have eq : (t,b) = (z,v) := by simpa [tryAt,same,found] using reply
      cases eq
      exact ⟨rfl,same,found⟩

theorem pick_reply {oracle : Oracle} {p : Input} {skip t : Nat} {band : Band} {v : Bool}
    (reply : pick oracle p skip band = some (t,v)) :
    ((positions band).1 = t ∨ (positions band).2 = t) ∧ t ≠ skip ∧ oracle (p,t) = some v := by
  cases first : tryAt oracle p skip (positions band).1 with
  | some firstReply =>
    have eq : firstReply = (t,v) := by simpa [pick,first] using reply
    have answer := first.trans (congrArg some eq)
    obtain ⟨eq,fresh,found⟩ := tryAt_reply answer
    exact ⟨.inl eq,fresh,found⟩
  | none =>
    by_cases same : (positions band).2 = (positions band).1
    · simp [pick,first,same] at reply
    · have answer : tryAt oracle p skip (positions band).2 = some (t,v) := by
        simpa [pick,first,same] using reply
      obtain ⟨eq,fresh,found⟩ := tryAt_reply answer
      exact ⟨.inr eq,fresh,found⟩

theorem respond_contracts {b t : Nat} {others : Band} {r : Row} {v : Bool}
    (openBand : r.2.1 < r.2.2) (lo : (positions r.2).1 ≤ t) (hi : t ≤ (positions r.2).2)
    (pending : (respond b others r t (some v)).1 = none) :
    3*gap (respond b others r t (some v)).2.2 ≤ 2*gap r.2 := by
  cases v
  · by_cases decisive : b ≤ t+others.1
    · simp [respond,decisive] at pending
    · simp only [respond,ite_eq_right decisive,positions,gap] at lo hi ⊢
      omega
  · by_cases decisive : t+others.2 ≤ b
    · simp [respond,decisive] at pending
    · simp only [respond,ite_eq_right decisive,positions,gap] at lo hi ⊢
      omega

def inspect (oracle : Oracle) (w : Edges) (b : Nat) (total : Band) (r : Row) : Response :=
  if r.2.1 < r.2.2 then
    let rest := otherBounds total r
    let primary := probeAt b r.2 rest
    match pick oracle (r.1,w) primary r.2 with
    | some (t,v) => respond b rest r t (some v)
    | none => (none,r)
  else (none,r)

theorem inspect_graph (oracle : Oracle) (w : Edges) (b : Nat) (total : Band) (r : Row) :
    (inspect oracle w b total r).2.1 = r.1 := by
  unfold inspect
  dsimp only
  split
  · split
    · exact respond_graph ..
    · rfl
  · rfl

theorem inspect_certified {oracle : Oracle} {w : Edges} {b : Nat} {total : Band} {r : Row}
    (sound : Sound oracle) (old : Certified (r.1,w) r.2) :
    Certified ((inspect oracle w b total r).2.1,w) (inspect oracle w b total r).2.2 := by
  unfold inspect
  dsimp only
  split
  · split
    · rename_i t v checked
      exact respond_certified old (fun _ h => sound _ _ ((Option.some.inj h) ▸ (pick_reply checked).2.2))
    · exact old
  · exact old

theorem inspect_decides {oracle : Oracle} {w : Edges} {b : Nat} {rows : List Row} {r : Row} {v : Bool}
    (sound : Sound oracle) (here : r ∈ rows) (apart : rows.Pairwise Apart)
    (valid : ∀ s ∈ rows, Certified (s.1,w) s.2)
    (found : (inspect oracle w b (totals rows) r).1 = some v) :
    v = true ↔ weightedWithin ((graphs rows,w),b) := by
  obtain ⟨rest,sum,cert,disjoint,same⟩ := component_rest here apart valid
  unfold inspect at found
  dsimp only at found
  split at found
  · split at found
    · rename_i t u checked
      have reply := (pick_reply checked).2.2
      rw [sum] at found
      exact (respond_decides disjoint cert (fun _ h => sound _ _ ((Option.some.inj h) ▸ reply)) found).trans (same b)
    · contradiction
  · contradiction

theorem inspect_decides_or_contracts {oracle : Oracle} {w : Edges} {b : Nat} {total : Band} {r : Row}
    (openBand : r.2.1 < r.2.2)
    (answer : (pick oracle (r.1,w) (probeAt b r.2 (otherBounds total r)) r.2).isSome = true) :
    (inspect oracle w b total r).1.isSome = true ∨
      3*gap (inspect oracle w b total r).2.2 ≤ 2*gap r.2 := by
  cases checked : pick oracle (r.1,w) (probeAt b r.2 (otherBounds total r)) r.2 with
  | none => simp [checked] at answer
  | some tv =>
    obtain ⟨t,v⟩ := tv
    have bounds := positions_inside openBand
    have tested := (pick_reply checked).1
    have low : (positions r.2).1 ≤ t := tested.elim le_of_eq (fun h => h ▸ bounds.2.1)
    have high : t ≤ (positions r.2).2 := tested.elim (fun h => h ▸ bounds.2.1) (fun h => h.ge)
    simp only [inspect,ite_eq_left openBand,checked]
    cases outcome : (respond b (otherBounds total r) r t (some v)).1 with
    | none => exact .inr (respond_contracts openBand low high outcome)
    | some _ => exact .inl rfl

def offers (oracle : Oracle) (q : WeightedQuery) (rows : List Row) : List Response :=
  let total := totals rows
  rows.map (inspect oracle q.1.2 q.2 total)

theorem offers_graphs (oracle : Oracle) (q : WeightedQuery) (rows : List Row) :
    (updated (offers oracle q rows)).map Prod.fst = rows.map Prod.fst := by
  simp [updated,offers,List.map_map,Function.comp_def,inspect_graph]

theorem sweep_exact {oracle : Oracle} {cap width : Nat} {q : WeightedQuery} {s : Repeated.State} {v : Bool}
    (sound : Sound oracle) (valid : Repeated.Sound cap width q s)
    (found : settle cap q (offers oracle q s.2) = some v) :
    v = true ↔ weightedWithin q := by
  let results := offers oracle q s.2
  have same : ∀ e, e ∈ graphs (updated results) ↔ e ∈ q.1.1 := by
    intro e
    change e ∈ ((updated results).map Prod.fst).flatten ↔ e ∈ q.1.1
    rw [offers_graphs oracle q s.2]
    exact valid.edges e
  have nextApart : (updated results).Pairwise Apart := by
    have h : List.Pairwise (fun a b : Edges => Disjoint (vertices a).toFinset (vertices b).toFinset)
        ((updated results).map Prod.fst) := by
      rw [offers_graphs oracle q s.2]
      exact List.pairwise_map.mpr valid.apart
    exact (List.pairwise_map (f := (Prod.fst : Row → Edges))).mp h
  have nextValid : ∀ r ∈ updated results, Certified (r.1,q.1.2) r.2 := by
    intro r hr
    obtain ⟨z,seen,rfl⟩ := List.mem_map.mp hr
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp seen
    exact inspect_certified sound (valid.valid c hc)
  change settle cap q results = some v at found
  cases vote : results.findSome? Prod.fst with
  | some value =>
    have eq : value = v := by simpa [settle,vote] using found
    subst value
    obtain ⟨r,here,answer⟩ := List.exists_of_findSome?_eq_some vote
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp here
    have semantics := inspect_decides sound hc valid.apart valid.valid answer
    have sameCover : weightedWithin ((graphs s.2,q.1.2),q.2) ↔ weightedWithin q := by
      change weightedWithin ((graphs s.2,q.1.2),q.2) ↔ weightedWithin ((q.1.1,q.1.2),q.2)
      simp only [weightedWithin,edgeCover,valid.edges]
    exact semantics.trans sameCover
  | none =>
    cases moved : applyRows q (updated results) with
    | none => simp [settle,vote,moved] at found
    | some residual =>
      have reduced : continueWith cap residual = some v := by simpa [settle,vote,moved] using found
      exact (continue_exact reduced).trans (apply_rows_exact nextApart nextValid same moved)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Flanks
