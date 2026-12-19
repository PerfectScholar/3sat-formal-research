import ResidualProbeSharedSeedPairCoverComponentBandStall
import ResidualProbeSharedSeedPairCoverComponentBandFlanksReplay

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

open TwinQuotient (weightedWithin readWeight)

set_option maxHeartbeats 1800000

private def cycle : Edges := [(0,0),(2,2),(0,1),(1,2),(2,3),(3,4),(4,0)]
private def weights : Edges := [(0,1),(1,1),(2,1),(3,1),(4,1)]
private def graph : Input := (cycle,weights)

private theorem previous_central : Repeated.steps 1 0 (graph,2) 1 = (some none,[(cycle,(0,5))]) :=
  Flanks.first_round_really_stalls

private theorem known_catalog : catalog 1 graph = [(cycle,(0,5))] :=
  stalled_start_catalog previous_central

private theorem at_two : ComponentBands.portfolio 1 0 (graph,2) = none := by
  have h : (Repeated.steps 1 0 (graph,2) 1).1 = some none := by rw [previous_central]
  have silent := (Repeated.steps_sound 1 0 (graph,2) 1).stalled h
  rw [previous_central] at silent
  have reply := silent.2.2 (cycle,(0,5)) (by simp) (by decide)
  change ComponentBands.portfolio 1 0 (graph,probeAt 2 (0,5) (otherBounds (totals [(cycle,(0,5))]) (cycle,(0,5)))) =
    none at reply
  rwa [singleton_probe] at reply

private theorem at_three : ComponentBands.portfolio 1 0 (graph,3) = none := by
  decide +kernel

private theorem at_one : ComponentBands.portfolio 1 0 (graph,1) = some false := by
  decide +kernel

attribute [local irreducible] ComponentBands.portfolio

private theorem lower_probe {b : Nat} (not_one : 1 ≠ b) :
    Flanks.pick (ComponentBands.portfolio 1 0) graph b (0,5) = some (1,false) := by
  have positions : Flanks.positions (0,5) = (1,3) := rfl
  have found : Flanks.tryAt (ComponentBands.portfolio 1 0) graph b 1 = some (1,false) := by
    simp [Flanks.tryAt,not_one,at_one]
  simp [Flanks.pick,positions,found]

private theorem narrowed_silent {b : Nat} :
    Flanks.pick (ComponentBands.portfolio 1 0) graph b (2,5) = none := by
  have positions : Flanks.positions (2,5) = (3,3) := rfl
  simp [Flanks.pick,positions,Flanks.tryAt,at_three]

theorem same_stall_at_two_and_three :
    Combined.run 1 0 (graph,2) = (some none,[(cycle,(2,5))]) ∧
    Combined.run 1 0 (graph,3) = (some none,[(cycle,(2,5))]) ∧
    Combined.portfolio 1 0 (graph,2) = none ∧ Combined.portfolio 1 0 (graph,3) = none := by
  have two := singleton_declines_after_refinement known_catalog (by decide : (0 : Nat) ≤ 2)
    (by decide : (2 : Nat) < 5) (by decide : (2 : Nat) ≤ 2) (by decide : (2 : Nat) < 5) at_two
    (singleton_flanks_refine (by decide : (0 : Nat) < 5) (by decide : (1 : Nat) < 2)
      (lower_probe (by decide))) narrowed_silent
  have three := singleton_declines_after_refinement known_catalog (by decide : (0 : Nat) ≤ 3)
    (by decide : (3 : Nat) < 5) (by decide : (2 : Nat) ≤ 3) (by decide : (3 : Nat) < 5) at_three
    (singleton_flanks_refine (by decide : (0 : Nat) < 5) (by decide : (1 : Nat) < 3)
      (lower_probe (by decide))) narrowed_silent
  exact ⟨two.1,three.1,two.2,three.2⟩

theorem opposite_answers_same_stall :
    ¬ weightedWithin (graph,2) ∧ weightedWithin (graph,3) ∧
    Combined.portfolio 1 0 (graph,2) = none ∧ Combined.portfolio 1 0 (graph,3) = none := by
  refine ⟨?_,?_,same_stall_at_two_and_three.2.2.1,same_stall_at_two_and_three.2.2.2⟩
  · rintro ⟨s,hit,pay⟩
    have v₀ : 0 ∈ s := (hit (0,0) (by simp [graph,cycle])).elim id id
    have v₂ : 2 ∈ s := (hit (2,2) (by simp [graph,cycle])).elim id id
    have either : 3 ∈ s ∨ 4 ∈ s := hit (3,4) (by simp [graph,cycle])
    change CoverPlateau.score weights s ≤ 2 at pay
    rcases either with v₃ | v₄
    · have subset : ({0,2,3} : Finset Nat) ⊆ s := by simp [Finset.insert_subset_iff,v₀,v₂,v₃]
      have total : CoverPlateau.score weights ({0,2,3} : Finset Nat) = 3 := by decide +kernel
      have lower := Finset.sum_le_sum_of_subset (f := readWeight weights) subset
      change CoverPlateau.score weights ({0,2,3} : Finset Nat) ≤ CoverPlateau.score weights s at lower
      omega
    · have subset : ({0,2,4} : Finset Nat) ⊆ s := by simp [Finset.insert_subset_iff,v₀,v₂,v₄]
      have total : CoverPlateau.score weights ({0,2,4} : Finset Nat) = 3 := by decide +kernel
      have lower := Finset.sum_le_sum_of_subset (f := readWeight weights) subset
      change CoverPlateau.score weights ({0,2,4} : Finset Nat) ≤ CoverPlateau.score weights s at lower
      omega
  · refine ⟨{0,2,3},?_,?_⟩
    · intro e edge
      change e ∈ cycle at edge
      simp [cycle] at edge
      rcases edge with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · decide +kernel

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.FactoredRewrite.Partial.Closure.ComponentBands.SharedProbe.Stall

