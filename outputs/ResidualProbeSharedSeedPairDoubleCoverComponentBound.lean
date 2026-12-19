import ResidualProbeSharedSeedPairDoubleCoverComponentForest

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch

theorem scan_price_window_bound (g : Edges) (fuel k : Nat) (floor : relaxation g ≤ 2*k) :
    (scanPrices g fuel k).2+Nat.fib (slack (g,k)+2) ≤ Nat.fib (slack (g,k+fuel)+2) := by
  induction fuel generalizing k with
  | zero => simp [scanPrices]
  | succ n ih =>
    have jump : slack (g,k+1)+2 = slack (g,k)+4 := by unfold slack; dsimp only; omega
    have recurrence : Nat.fib (slack (g,k)+4) = Nat.fib (slack (g,k)+2)+Nat.fib (slack (g,k)+3) :=
      Nat.fib_add_two (n := slack (g,k)+2)
    have next := ih (k+1) (by omega)
    have endAt : k+1+n = k+(n+1) := by omega
    rw [jump,recurrence,endAt] at next
    have probe := (solve_search_tree_bound (g,k)).1
    cases found : (solveMeasured (g,k)).1
    · simp only [scanPrices,found,Bool.false_eq_true,ite_false]
      omega
    · have larger : slack (g,k)+4 ≤ slack (g,k+(n+1))+2 := by unfold slack; dsimp only; omega
      have monotone := Nat.fib_mono larger
      rw [recurrence] at monotone
      simp only [scanPrices,found,ite_true]
      omega

theorem capped_price_window_bound (g : Edges) (limit : Nat) :
    (cappedPrice g limit).2 ≤ Nat.fib (2*limit-relaxation g+4) := by
  by_cases room : firstBudget g ≤ limit
  · have floor : relaxation g ≤ 2*firstBudget g := by unfold firstBudget; omega
    have bound := scan_price_window_bound g (limit+1-firstBudget g) (firstBudget g) floor
    have finalCap : slack (g,firstBudget g+(limit+1-firstBudget g))+2 = 2*limit-relaxation g+4 := by
      unfold slack
      dsimp only
      omega
    rw [finalCap] at bound
    rw [cappedPrice,ite_eq_left room]
    omega
  · simp [cappedPrice,room]

theorem single_component_budget_bound (g : Edges) (remaining : Nat) :
    (cappedPrice g (componentLimit g remaining)).2 ≤ Nat.fib (min (gap g) remaining+4) := by
  by_cases h : gap g ≤ remaining
  · rw [min_eq_left h]
    exact capped_price_tree_bound g _
  · rw [min_eq_right (by omega : remaining ≤ gap g)]
    have cap : componentLimit g remaining ≤ (relaxation g+remaining)/2 := min_le_right _ _
    exact (capped_price_window_bound g _).trans (Nat.fib_mono (by omega))

def budgetTreeBound (parts : List Edges) (s : Nat) : Nat :=
  (parts.map fun g => Nat.fib (min (gap g) s+4)).sum

theorem budget_tree_bound_mono (parts : List Edges) {a b : Nat} (h : a ≤ b) :
    budgetTreeBound parts a ≤ budgetTreeBound parts b := by
  induction parts with
  | nil => rfl
  | cons g tail ih =>
    have first : min (gap g) a ≤ min (gap g) b := min_le_min le_rfl h
    exact Nat.add_le_add (Nat.fib_mono (Nat.add_le_add_right first 4)) ih

theorem spend_budget_tree_bound (parts : List Edges) (remaining : Nat) :
    (spend parts remaining).2 ≤ budgetTreeBound parts remaining := by
  induction parts generalizing remaining with
  | nil => simp [spend,budgetTreeBound]
  | cons g tail ih =>
    let result := cappedPrice g (componentLimit g remaining)
    have price := single_component_budget_bound g remaining
    cases readPrice : result.1 with
    | none =>
      simp only [spend,← show result = cappedPrice g (componentLimit g remaining) from rfl,readPrice,
        budgetTreeBound,List.map_cons,List.sum_cons]
      exact price.trans (Nat.le_add_right _ _)
    | some cost =>
      simp only [spend,← show result = cappedPrice g (componentLimit g remaining) from rfl,readPrice,
        budgetTreeBound,List.map_cons,List.sum_cons]
      exact Nat.add_le_add price ((ih _).trans (budget_tree_bound_mono tail (Nat.sub_le ..)))

theorem solve_factored_budget_tree_bound (q : SearchQuery) :
    (solveFactoredMeasured q).2 ≤ budgetTreeBound (Components.split q.1) (slack q) := by
  by_cases fits : totalRelaxation (Components.split q.1) ≤ 2*q.2
  · simpa only [solveFactoredMeasured,ite_eq_left fits,slack,split_relaxation_eq q.1] using
      spend_budget_tree_bound (Components.split q.1) (2*q.2-totalRelaxation (Components.split q.1))
  · simp [solveFactoredMeasured,fits]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch
