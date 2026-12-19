import ResidualProbeSharedSeedPairDoubleCoverComponentNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation

open Pivot (Exact drop drop_iff neighbors)

abbrev Priced := List (Edges × Nat)

def readPrices : List Edges → Nat → Option Priced × Nat
  | [],_ => (some [],0)
  | h::rest,remaining =>
    let price := cappedPrice h (componentLimit h remaining)
    match price.1 with
    | none => (none,price.2)
    | some cost =>
      let tail := readPrices rest (remaining-(2*cost-relaxation h))
      (tail.1.map ((h,cost)::·),price.2+tail.2)

theorem read_prices_spec (parts : List Edges) (remaining : Nat) :
    (readPrices parts remaining).1 =
      if totalGap parts ≤ remaining then some (parts.map fun h => (h,minimumCost h)) else none := by
  induction parts generalizing remaining with
  | nil => simp [readPrices,totalGap]
  | cons h rest ih =>
    have one := capped_price_value (minimum_cost_exact h) (componentLimit h remaining)
    by_cases fits : gap h ≤ remaining
    · have pay : (cappedPrice h (componentLimit h remaining)).1 = some (minimumCost h) := by
        simpa only [ite_eq_left ((component_limit_exact h remaining).mpr fits)] using one
      have whole : gap h+totalGap rest ≤ remaining ↔ totalGap rest ≤ remaining-gap h := by omega
      simp only [readPrices,pay,show 2*minimumCost h-relaxation h = gap h from rfl,ih,
        totalGap,List.map_cons,List.sum_cons]
      change (if totalGap rest ≤ remaining-gap h then some _ else none).map _ =
        if gap h+totalGap rest ≤ remaining then some _ else none
      simp only [whole]
      split <;> rfl
    · have fail : (cappedPrice h (componentLimit h remaining)).1 = none := by
        simpa only [ite_eq_right (fun h' => fits ((component_limit_exact h remaining).mp h'))] using one
      have whole : ¬ totalGap (h::rest) ≤ remaining := by
        change ¬ gap h+totalGap rest ≤ remaining
        omega
      simp [readPrices,fail,whole]

theorem read_prices_nodes (parts : List Edges) (remaining : Nat) :
    (readPrices parts remaining).2 = (spend parts remaining).2 := by
  induction parts generalizing remaining with
  | nil => rfl
  | cons h tail ih =>
    cases result : (cappedPrice h (componentLimit h remaining)).1 <;>
      simp only [readPrices,spend,result,ih]

def fundedPrices (g : Edges) (k : Nat) : Option Priced × Nat :=
  (initialForest (g,k)).elim (none,0) (fun p => readPrices p.1 p.2)

theorem funded_prices_spec (g : Edges) (k : Nat) :
    (fundedPrices g k).1 =
      if (Components.split g |>.map minimumCost).sum ≤ k then
        some ((Components.split g).map fun h => (h,minimumCost h))
      else none := by
  let parts := Components.split g
  have add := total_gap_add parts
  by_cases fits : totalRelaxation parts ≤ 2*k
  · have budget : totalGap parts ≤ 2*k-totalRelaxation parts ↔ (parts.map minimumCost).sum ≤ k := by omega
    simp only [fundedPrices,initialForest,← show parts = Components.split g from rfl,fits,ite_true,
      Option.elim,read_prices_spec,budget]
  · have fail : ¬ (parts.map minimumCost).sum ≤ k := by omega
    simp [fundedPrices,initialForest,← show parts = Components.split g from rfl,fits,fail]

theorem funded_prices_nodes (g : Edges) (k : Nat) :
    (fundedPrices g k).2 = (solveFactoredMeasured (g,k)).2 := by
  rw [solve_factored_uses_initial]
  unfold fundedPrices
  cases initialForest (g,k) with
  | none => rfl
  | some p => exact read_prices_nodes p.1 p.2

def localPins (h : Edges) (pins : List Nat) : List Nat :=
  pins.filter fun x => (vertices h).contains x

theorem local_pins_exact (h : Edges) (pins : List Nat) (x : Nat) :
    x ∈ localPins h pins ↔ x ∈ pins ∧ x ∈ vertices h := by simp [localPins]

def tieProbe (h : Edges) (pins : List Nat) (price : Nat) : SearchResult :=
  if pins.length ≤ price ∧ paidRelaxation h pins ≤ 2*price then
    solveMeasured (drop h pins,price-pins.length)
  else (false,0)

theorem tie_probe_exact {h : Edges} {pins : List Nat} (nodup : pins.Nodup) (active : pins ⊆ vertices h) (price : Nat) :
    (tieProbe h pins price).1 = true ↔
      ∃ s : Finset Nat, edgeCover h s ∧ pins.toFinset ⊆ s ∧ s.card ≤ price := by
  rw [force_budget nodup active]
  by_cases enough : pins.length ≤ price ∧ paidRelaxation h pins ≤ 2*price
  · rw [tieProbe,ite_eq_left enough,← solve_exact]
    simp only [solve,enough.1,true_and]
  · rw [tieProbe,ite_eq_right enough]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨charge,within⟩
    have residual := minimum_cost_exact (drop h pins)
    have room := (Pendant.within_cost residual _).mp within
    have bound := relaxation_le_twice_cost residual
    apply enough
    refine ⟨charge,?_⟩
    unfold paidRelaxation
    omega

theorem local_tie_probe_exact (h : Edges) (pins : List Nat) (nodup : pins.Nodup) :
    (tieProbe h (localPins h pins) (minimumCost h)).1 = true ↔
      ∃ s : Finset Nat, s ⊆ (vertices h).toFinset ∧
        edgeCover h s ∧ (localPins h pins).toFinset ⊆ s ∧ s.card ≤ minimumCost h := by
  have unique : (localPins h pins).Nodup := nodup.filter _
  have active : localPins h pins ⊆ vertices h := fun x hx => ((local_pins_exact h pins x).mp hx).2
  rw [tie_probe_exact unique active]
  constructor
  · rintro ⟨s,hit,paid,count⟩
    let t := s ∩ (vertices h).toFinset
    have sub : t ⊆ s := Finset.inter_subset_left
    refine ⟨t,Finset.inter_subset_right,?_,?_,(Finset.card_le_card sub).trans count⟩
    · intro e he
      exact (hit e he).imp (fun found => Finset.mem_inter.mpr ⟨found,
        List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inl rfl⟩)⟩)
        (fun found => Finset.mem_inter.mpr ⟨found,List.mem_toFinset.mpr (vertices_iff.mpr ⟨e,he,Or.inr rfl⟩)⟩)
    · intro x hx
      exact Finset.mem_inter.mpr ⟨paid hx,List.mem_toFinset.mpr ((local_pins_exact h pins x).mp (List.mem_toFinset.mp hx)).2⟩
  · rintro ⟨s,_,hit,paid,count⟩
    exact ⟨s,hit,paid,count⟩

theorem tie_probe_bound {h : Edges} {pins : List Nat} (nodup : pins.Nodup) (active : pins ⊆ vertices h) :
    (tieProbe h pins (minimumCost h)).2+1 ≤ Nat.fib (gap h+3) := by
  by_cases enough : pins.length ≤ minimumCost h ∧ paidRelaxation h pins ≤ 2*minimumCost h
  · obtain ⟨t,_,hit,size,_,_⟩ := extend_relaxation nodup active
    have lower := (relaxation_exact h).2 t hit
    rw [size] at lower
    have viable : relaxation (drop h pins) ≤ 2*(minimumCost h-pins.length) := by
      obtain ⟨charge,unfolded⟩ := enough
      unfold paidRelaxation at unfolded
      omega
    have compare := viable_branch_slack (g := h) (pins := pins) (s := 0) enough.1 viable (by simpa using lower)
    have measured := (solve_search_tree_bound (drop h pins,minimumCost h-pins.length)).1
    rw [tieProbe,ite_eq_left enough]
    exact measured.trans (Nat.fib_mono (Nat.add_le_add_right (by simpa [slack,gap] using compare) 3))
  · rw [tieProbe,ite_eq_right enough]
    exact (by decide : 1 ≤ Nat.fib 3).trans (Nat.fib_mono (by omega))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation
