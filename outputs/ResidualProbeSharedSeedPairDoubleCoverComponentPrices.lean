import ResidualProbeSharedSeedPairDoubleCoverSearchTree

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch

open Pivot (Exact)

abbrev PriceRun := Option Nat × Nat

def firstBudget (g : Edges) : Nat := (relaxation g+1)/2

def scanPrices (g : Edges) : Nat → Nat → PriceRun
  | 0,_ => (none,0)
  | fuel+1,k =>
    let result := solveMeasured (g,k)
    if result.1 then (some k,result.2) else
      let next := scanPrices g fuel (k+1)
      (next.1,result.2+next.2)

def cappedPrice (g : Edges) (limit : Nat) : PriceRun :=
  if firstBudget g ≤ limit then scanPrices g (limit+1-firstBudget g) (firstBudget g) else (none,0)

def minimumCost (g : Edges) : Nat := (cappedPrice g (vertices g).length).1.getD 0

def gap (g : Edges) : Nat := 2*minimumCost g-relaxation g

theorem relaxation_le_twice_cost {g : Edges} {n : Nat} (cert : Exact g n) : relaxation g ≤ 2*n := by
  obtain ⟨t,_,cover,size⟩ := cert.1
  have all : edgeCover (lifted g) (packed t t) := packed_cover.mpr fun e he => ⟨cover e he,(cover e he).symm⟩
  have lower := (relaxation_exact g).2 _ all
  rw [packed_card,size] at lower
  omega

theorem first_budget_le_cost {g : Edges} {n : Nat} (cert : Exact g n) : firstBudget g ≤ n := by
  have enough := relaxation_le_twice_cost cert
  unfold firstBudget
  omega

private theorem yes_at_budget {g : Edges} {n k : Nat} (best : Exact g n) :
    (solveMeasured (g,k)).1 = true ↔ n ≤ k :=
  (solve_exact (g,k)).trans (Pendant.within_cost best k)

theorem scan_price_value {g : Edges} {opt : Nat} (best : Exact g opt) (fuel k : Nat) (order : k ≤ opt) :
    (scanPrices g fuel k).1 = if opt < k+fuel then some opt else none := by
  induction fuel generalizing k with
  | zero => simp [scanPrices,Nat.not_lt_of_ge order]
  | succ n ih =>
    cases given : (solveMeasured (g,k)).1
    · have low : k < opt := by
        by_contra enough
        have yes := (yes_at_budget best).mpr (Nat.le_of_not_gt enough)
        simp [given] at yes
      have next := ih (k+1) low
      have same : k+1+n = k+(n+1) := by omega
      simpa only [scanPrices,given,Bool.false_eq_true,ite_false,same] using next
    · have enough := (yes_at_budget best).mp given
      have same : k = opt := Nat.le_antisymm order enough
      simp only [scanPrices,given,ite_true]
      simp [same]

theorem capped_price_value {g : Edges} {opt : Nat} (best : Exact g opt) (limit : Nat) :
    (cappedPrice g limit).1 = if opt ≤ limit then some opt else none := by
  have floor := first_budget_le_cost best
  by_cases room : firstBudget g ≤ limit
  · rw [cappedPrice,ite_eq_left room,scan_price_value best _ _ floor]
    have stops : opt < firstBudget g+(limit+1-firstBudget g) ↔ opt ≤ limit := by omega
    simp only [stops]
  · have no : ¬opt ≤ limit := fun h => room (floor.trans h)
    simp [cappedPrice,room,no]

theorem minimum_cost_exact (g : Edges) : Exact g (minimumCost g) := by
  obtain ⟨n,price⟩ := Pendant.exact_exists g
  have count := price.2 (vertices g).toFinset (fun e present => .inl (List.mem_toFinset.mpr
    (vertices_iff.mpr ⟨e,present,.inl rfl⟩)))
  have card : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  rw [card] at count
  simpa only [minimumCost,capped_price_value price,ite_eq_left count,Option.getD_some] using price

theorem minimum_cost_le_active (g : Edges) : minimumCost g ≤ (vertices g).length := by
  have cost := (minimum_cost_exact g).2 (vertices g).toFinset (fun e present => .inl
    (List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,present,.inl rfl⟩)))
  have count : (vertices g).toFinset.card = (vertices g).length :=
    List.toFinset_card_of_nodup (List.nodup_dedup _)
  exact count ▸ cost

theorem gap_add_relaxation (g : Edges) : relaxation g+gap g = 2*minimumCost g := by
  have bound := relaxation_le_twice_cost (minimum_cost_exact g)
  unfold gap
  omega

theorem scan_price_telescopes {g : Edges} {opt : Nat} (best : Exact g opt) (fuel k : Nat)
    (floor : relaxation g ≤ 2*k) (below : k ≤ opt) :
    (scanPrices g fuel k).2+Nat.fib (slack (g,k)+2) ≤ Nat.fib (2*opt-relaxation g+4) := by
  induction fuel generalizing k with
  | zero =>
    simp only [scanPrices,Nat.zero_add]
    apply Nat.fib_mono
    unfold slack
    dsimp only
    omega
  | succ n ih =>
    have recurrence : Nat.fib (slack (g,k)+4) = Nat.fib (slack (g,k)+2)+Nat.fib (slack (g,k)+3) :=
      Nat.fib_add_two (n := slack (g,k)+2)
    have probe := (solve_search_tree_bound (g,k)).1
    cases got : (solveMeasured (g,k)).1
    · have low : k < opt := by
        by_contra enough
        have yes := (yes_at_budget best).mpr (Nat.le_of_not_gt enough)
        simp [got] at yes
      have next := ih (k+1) (by omega) low
      have stride : slack (g,k+1)+2 = slack (g,k)+4 := by unfold slack; dsimp only; omega
      rw [stride,recurrence] at next
      simp only [scanPrices,got,Bool.false_eq_true,ite_false]
      omega
    · have enough := (yes_at_budget best).mp got
      have same : k = opt := Nat.le_antisymm below enough
      have agrees : slack (g,k)+4 = 2*opt-relaxation g+4 := by simp [slack,same]
      rw [← agrees,recurrence]
      simp only [scanPrices,got,ite_true]
      omega

theorem capped_price_tree_bound (g : Edges) (limit : Nat) : (cappedPrice g limit).2 ≤ Nat.fib (gap g+4) := by
  by_cases room : firstBudget g ≤ limit
  · rw [cappedPrice,ite_eq_left room]
    have floor : relaxation g ≤ 2*firstBudget g := by unfold firstBudget; omega
    have sum := scan_price_telescopes (minimum_cost_exact g) (limit+1-firstBudget g) (firstBudget g)
      floor (first_budget_le_cost (minimum_cost_exact g))
    unfold gap
    omega
  · simp [cappedPrice,room]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch
