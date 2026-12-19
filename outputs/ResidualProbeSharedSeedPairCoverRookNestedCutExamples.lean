import ResidualProbeSharedSeedPairCoverRookNestedCut
import ResidualProbeSharedSeedPairCoverRookComponentPriceExamples

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut.Examples

open CoverPlateau (score)
open TwinQuotient (weightedWithin)
open RookCliqueCut (clique cuts outside)

private def leftCycle : Edges := [(1,3),(3,4),(4,5),(5,2),(2,1)]
private def rightCycle : Edges := [(6,8),(8,9),(9,10),(10,7),(7,6)]
private def separate : Edges := leftCycle ++ rightCycle
private def big : Nat := 2^40
private def prices : Edges := [(1,1),(2,1),(3,1),(4,1),(5,1),(6,big),(7,big),(8,big),(9,big),(10,big)]
private def price : Nat := 3 + 3*big
private def oneHub : Edges := separate ++ [(1,11),(6,11)]
private def twoHubs : Edges := oneHub ++ [(2,12),(7,12),(11,12)]
private def twoCut : List Nat := RookRecovery.star twoHubs (11,12)

set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

private theorem previous_price : RookComponentPrice.minimum (separate,prices) = some price :=
  RookComponentPrice.Examples.separate_price

theorem previous_declines_one_hub (budget : Nat) : RookComponentPrice.solve ((oneHub,prices),budget) = none :=
  RookComponentPrice.Examples.connected_boundary budget

private theorem price_from_cut {g : Edges} {cut : List Nat}
    (listed : cut ∈ cuts g) (ok : clique g cut = true)
    (remainder : Pivot.drop g cut = separate)
    (yes : weightedWithin ((g,prices),price)) (no : ¬ weightedWithin ((g,prices),price-1)) :
    minimum (g,prices) = some price := by
  cases output : minimum (g,prices) with
  | none =>
    have absent := (minimum_none (g,prices)).mp output cut listed ok
    change RookComponentPrice.minimum (Pivot.drop g cut,prices) = none at absent
    rw [remainder,previous_price] at absent
    cases absent
  | some c =>
    have upper := (minimum_exact output price).mpr yes
    have lower : ¬ c ≤ price-1 := fun h => no ((minimum_exact output (price-1)).mp h)
    have pos : 0 < price := by decide
    have equal : c = price := by omega
    exact congrArg some equal

private theorem lower_from_cycles {g : Edges} (inside : separate ⊆ g) :
    ¬ weightedWithin ((g,prices),price-1) := by
  rintro ⟨s,hit,bound⟩
  have base : weightedWithin ((separate,prices),price-1) :=
    ⟨s,fun _ he => hit _ (inside he),bound⟩
  have impossible := ((RookComponentPrice.minimum_exact previous_price).within (price-1)).mpr base
  have pos : 0 < price := by decide
  omega

private theorem covered_at_price {g : Edges} (s : Finset Nat)
    (passes : g.all (fun e => decide (e.1 ∈ s ∨ e.2 ∈ s)) = true)
    (enough : score prices s ≤ price) : weightedWithin ((g,prices),price) :=
  ⟨s,fun e he => of_decide_eq_true (List.all_eq_true.mp passes e he),enough⟩

theorem one_hub_omission :
    (outside oneHub [11] (some 11)).toFinset = ({1,6} : Finset Nat) := by decide +kernel

theorem one_hub_price : minimum (oneHub,prices) = some price := by
  apply price_from_cut (cut := [11]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact covered_at_price {1,4,5,6,9,10} (by decide +kernel) (by decide +kernel)
  · exact lower_from_cycles (fun _ h => List.mem_append_left _ h)

theorem one_hub_accepts : solve ((oneHub,prices),price) = some true := by
  simp [solve,one_hub_price]

theorem one_hub_rejects : solve ((oneHub,prices),price-1) = some false := by
  rw [solve,one_hub_price]
  decide +kernel

theorem two_hub_candidate : twoCut ∈ cuts twoHubs := by
  have edge : (11,12) ∈ twoHubs := by decide
  have found : twoCut ∈ RookRecovery.stars twoHubs := List.mem_dedup.mpr (List.mem_map_of_mem edge)
  simp [cuts,found]

theorem two_hub_three_states : (RookCliqueCut.choices twoCut).length = 3 := by decide +kernel

theorem two_hub_price : minimum (twoHubs,prices) = some price := by
  apply price_from_cut two_hub_candidate (by decide +kernel) (by decide +kernel)
  · exact covered_at_price {1,4,5,6,9,10,11,12} (by decide +kernel) (by decide +kernel)
  · exact lower_from_cycles (fun _ h => List.mem_append_left _ (List.mem_append_left _ h))

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.RookNestedCut.Examples
