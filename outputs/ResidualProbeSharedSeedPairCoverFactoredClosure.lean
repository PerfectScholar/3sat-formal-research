import ResidualProbeSharedSeedPairCoverFactoredPartial

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure

open Function
open TwinQuotient (WeightedQuery weightedWithin)

abbrev Scan := Bool × WeightedQuery

namespace Schedule

def tick (move : WeightedQuery → Option WeightedQuery) (q : WeightedQuery) : WeightedQuery :=
  (move q).getD q

def scan (move : WeightedQuery → Option WeightedQuery) (s : Scan) : Scan :=
  if s.1 then s else (move s.2).elim (true,s.2) (fun q => (false,q))

theorem iterate_exact {move : WeightedQuery → Option WeightedQuery}
    (correct : ∀ {q next}, move q = some next → (weightedWithin next ↔ weightedWithin q))
    (q : WeightedQuery) (i : Nat) : weightedWithin ((tick move)^[i] q) ↔ weightedWithin q := by
  have one (s : WeightedQuery) : weightedWithin (tick move s) ↔ weightedWithin s := by
    cases h : move s with
    | none => simp [tick,h]
    | some next => simpa [tick,h] using correct h
  induction i with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply']; exact (one _).trans ih

theorem iterate_stops {move : WeightedQuery → Option WeightedQuery} {rank : WeightedQuery → Nat}
    (decreases : ∀ {q next}, move q = some next → rank next < rank q)
    (q : WeightedQuery) (i : Nat) (fuel : rank q ≤ i) : move ((tick move)^[i] q) = none := by
  induction i generalizing q with
  | zero =>
    cases h : move q with
    | none => exact h
    | some next => have drop := decreases h; omega
  | succ i ih =>
    cases h : move q with
    | none =>
      have fixed : tick move q = q := by simp [tick,h]
      rwa [iterate_fixed fixed]
    | some next =>
      have smaller := decreases h
      rw [iterate_succ_apply,show tick move q = next by simp [tick,h]]
      exact ih next (by omega)

theorem scan_marks {move : WeightedQuery → Option WeightedQuery} {s : Scan}
    (h : s.1 = true → move s.2 = none) :
    (scan move s).1 = true → move (scan move s).2 = none := by
  rcases s with ⟨flag,q⟩
  cases flag
  · cases found : move q <;> simp [scan,found]
  · exact h

theorem scan_projection {move : WeightedQuery → Option WeightedQuery} {s : Scan}
    (h : s.1 = true → move s.2 = none) : (scan move s).2 = tick move s.2 := by
  rcases s with ⟨flag,q⟩
  cases flag
  · cases found : move q <;> simp [scan,tick,found]
  · have done : move q = none := h rfl
    simp [scan,tick,done]

theorem scan_iterates (move : WeightedQuery → Option WeightedQuery) (q : WeightedQuery) (i : Nat) :
    ((scan move)^[i] (false,q)).2 = (tick move)^[i] q := by
  have projects (i : Nat) {s : Scan} (h : s.1 = true → move s.2 = none) :
      ((scan move)^[i] s).2 = (tick move)^[i] s.2 := by
    induction i generalizing s with
    | zero => rfl
    | succ i ih =>
      rw [iterate_succ_apply,ih (scan_marks h),scan_projection h,iterate_succ_apply]
  exact projects _ (s := (false,q)) (by simp)

end Schedule

def tidy (q : WeightedQuery) : WeightedQuery := ((q.1.1.dedup,q.1.2),q.2)

theorem tidy_exact (q : WeightedQuery) : weightedWithin (tidy q) ↔ weightedWithin q := by
  constructor
  · rintro ⟨s,hit,cost⟩
    exact ⟨s,fun e he => hit e (List.mem_dedup.mpr he),cost⟩
  · rintro ⟨s,hit,cost⟩
    exact ⟨s,fun e he => hit e (List.mem_dedup.mp he),cost⟩

theorem tidy_count (q : WeightedQuery) :
    (vertices (tidy q).1.1).length = (vertices q.1.1).length := by
  have same : (vertices (tidy q).1.1).toFinset = (vertices q.1.1).toFinset := by
    ext x
    simp only [tidy,List.mem_toFinset,vertices_iff,List.mem_dedup]
  exact (List.toFinset_card_of_nodup (List.nodup_dedup _)).symm.trans
    ((congrArg Finset.card same).trans (List.toFinset_card_of_nodup (List.nodup_dedup _)))

theorem tidy_edge_count (q : WeightedQuery) :
    (tidy q).1.1.length ≤ (vertices q.1.1).length * (vertices q.1.1).length := by
  have subset : (tidy q).1.1.toFinset ⊆ (vertices q.1.1).toFinset ×ˢ (vertices q.1.1).toFinset := by
    intro e he
    have seen : e ∈ q.1.1 := List.mem_dedup.mp (List.mem_toFinset.mp he)
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,seen,.inl rfl⟩),
      List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,seen,.inr rfl⟩)⟩
  have bound := Finset.card_le_card subset
  have edgeLen : (tidy q).1.1.toFinset.card = (tidy q).1.1.length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  have vertexLen : (vertices q.1.1).toFinset.card = (vertices q.1.1).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [Finset.card_product,edgeLen,vertexLen] at bound
  exact bound

def step (width : Nat) (q : WeightedQuery) : Option WeightedQuery :=
  if q = WeightedTwins.rejected then none else (Partial.discover width q).map tidy

def tick (width : Nat) (q : WeightedQuery) : WeightedQuery := (step width q).getD q

def rank (q : WeightedQuery) : Nat :=
  if q = WeightedTwins.rejected then 0 else (vertices q.1.1).length + 1

theorem step_exact {width : Nat} {q next : WeightedQuery} (s : step width q = some next) :
    weightedWithin next ↔ weightedWithin q := by
  unfold step at s
  split at s
  next => contradiction
  next =>
    obtain ⟨out,prior,rfl⟩ := Option.map_eq_some_iff.mp s
    exact (tidy_exact _).trans (Partial.discover_refines prior).1.symm

theorem step_decreases {width : Nat} {q next : WeightedQuery} (s : step width q = some next) :
    rank next < rank q := by
  unfold step at s
  split at s
  next => contradiction
  next active =>
    obtain ⟨out,prior,rfl⟩ := Option.map_eq_some_iff.mp s
    unfold rank
    rw [ite_eq_right active]
    rcases (Partial.discover_refines prior).2 with rfl | smaller
    · have terminal : tidy WeightedTwins.rejected = WeightedTwins.rejected := by decide
      simp [terminal]
    · split
      next => omega
      next => rw [tidy_count]; omega

theorem step_vertex_bound {width : Nat} {q next : WeightedQuery} {n : Nat}
    (one : 1 ≤ n) (within : (vertices q.1.1).length ≤ n) (s : step width q = some next) :
    (vertices next.1.1).length ≤ n := by
  unfold step at s
  split at s
  next => contradiction
  next =>
    obtain ⟨out,prior,rfl⟩ := Option.map_eq_some_iff.mp s
    rw [tidy_count]
    rcases (Partial.discover_refines prior).2 with rfl | smaller
    · exact one
    · exact (Nat.le_of_lt smaller).trans within

theorem iterate_exact (width : Nat) (q : WeightedQuery) (i : Nat) :
    weightedWithin ((tick width)^[i] q) ↔ weightedWithin q :=
  Schedule.iterate_exact step_exact q i

theorem iterate_stops (width : Nat) (q : WeightedQuery) (i : Nat) (fuel : rank q ≤ i) :
    step width ((tick width)^[i] q) = none :=
  Schedule.iterate_stops step_decreases q i fuel

def scan (width : Nat) (s : Scan) : Scan :=
  if s.1 then s else (step width s.2).elim (true,s.2) (fun q => (false,q))

def fuel (q : WeightedQuery) : Nat := (vertices q.1.1).length + 1

def close (width : Nat) (q : WeightedQuery) : WeightedQuery :=
  ((scan width)^[fuel q] (false,q)).2

theorem scan_marks {width : Nat} {s : Scan} (h : s.1 = true → step width s.2 = none) :
    (scan width s).1 = true → step width (scan width s).2 = none :=
  Schedule.scan_marks h

theorem scan_projection {width : Nat} {s : Scan} (h : s.1 = true → step width s.2 = none) :
    (scan width s).2 = tick width s.2 :=
  Schedule.scan_projection h

theorem scan_iterates (width : Nat) (q : WeightedQuery) (i : Nat) :
    ((scan width)^[i] (false,q)).2 = (tick width)^[i] q :=
  Schedule.scan_iterates (step width) q i

theorem close_eq (width : Nat) (q : WeightedQuery) : close width q = (tick width)^[fuel q] q :=
  scan_iterates width q (fuel q)

theorem close_exact (width : Nat) (q : WeightedQuery) :
    weightedWithin (close width q) ↔ weightedWithin q := by
  rw [close_eq]
  exact iterate_exact _ _ _

theorem close_stops (width : Nat) (q : WeightedQuery) : step width (close width q) = none := by
  rw [close_eq]
  exact iterate_stops _ _ _ (by unfold rank fuel; split <;> omega)

theorem close_exhausted (width : Nat) (q : WeightedQuery) :
    close width q = WeightedTwins.rejected ∨ Partial.discover width (close width q) = none := by
  by_cases terminal : close width q = WeightedTwins.rejected
  · exact .inl terminal
  · apply Or.inr
    have closed := close_stops width q
    unfold step at closed
    rw [ite_eq_right terminal] at closed
    cases found : Partial.discover width (close width q)
    · rfl
    · simp [found] at closed

theorem close_idempotent (width : Nat) (q : WeightedQuery) :
    close width (close width q) = close width q := by
  rw [close_eq]
  exact iterate_fixed (by simp [tick,close_stops]) _

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure
