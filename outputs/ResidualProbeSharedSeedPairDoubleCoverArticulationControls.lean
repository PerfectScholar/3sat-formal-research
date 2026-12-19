import ResidualProbeSharedSeedPairDoubleCoverArticulationNative

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation

private def triangleLeft : Edges := [(1,2),(2,3),(3,1)]
private def triangleRight : Edges := [(4,5),(5,6),(6,4)]
private def lobes : Edges := triangleLeft++triangleRight

private def balanced : Edges := [(0,1),(0,2),(0,4),(0,5)]++lobes
private def crowded : Edges := [(0,1),(0,2),(0,3),(0,4)]++lobes

theorem same_cut_different_pins :
    Pivot.drop balanced [0] = lobes ∧ Pivot.drop crowded [0] = lobes ∧
      (Pivot.neighbors balanced 0).toFinset = {1,2,4,5} ∧
        (Pivot.neighbors crowded 0).toFinset = {1,2,3,4} := by
  decide +kernel

theorem cut_detected_connected_controls :
    (Components.split balanced).length = 1 ∧ (Components.split crowded).length = 1 ∧
      findCut balanced = some 0 ∧ findCut crowded = some 0 := by
  decide +kernel

private theorem left_minimum : Pivot.Exact triangleLeft 2 := by
  refine ⟨⟨{1,2},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover triangleLeft
    decide +kernel
  · intro s hit
    have fixed := (checked_one_iff_fixed triangleLeft).mp (by decide +kernel)
    have bound := Tie.stalled_strict_bound fixed (by decide +kernel) hit
    have active : (vertices triangleLeft).toFinset.card = 3 := by decide +kernel
    omega

private theorem right_minimum : Pivot.Exact triangleRight 2 := by
  refine ⟨⟨{4,5},by decide +kernel,?_,by decide +kernel⟩,?_⟩
  · unfold edgeCover triangleRight
    decide +kernel
  · intro s hit
    have fixed := (checked_one_iff_fixed triangleRight).mp (by decide +kernel)
    have bound := Tie.stalled_strict_bound fixed (by decide +kernel) hit
    have active : (vertices triangleRight).toFinset.card = 3 := by decide +kernel
    omega

private theorem lobes_base : baseCost lobes = 4 := by
  have apart : Disjoint (vertices triangleLeft).toFinset (vertices triangleRight).toFinset := by decide +kernel
  have explicit : Pivot.Exact lobes 4 := Components.exact_append apart left_minimum right_minimum
  obtain ⟨s,_,hitS,countS⟩ := explicit.1
  obtain ⟨t,_,hitT,countT⟩ := (optimum_base lobes).1
  exact Nat.le_antisymm (countS ▸ (optimum_base lobes).2 s hitS) (countT ▸ explicit.2 t hitT)

theorem common_base_four :
    baseCost (Pivot.drop balanced [0]) = 4 ∧ baseCost (Pivot.drop crowded [0]) = 4 := by
  rw [same_cut_different_pins.1,same_cut_different_pins.2.1]
  exact ⟨lobes_base,lobes_base⟩

private theorem crowded_not_within : ¬ Tie.FixedPoint.within (crowded,4) := by
  intro within
  have atBase : Tie.FixedPoint.within (crowded,baseCost (Pivot.drop crowded [0])) :=
    common_base_four.2.symm ▸ within
  obtain ⟨s,hit,pins,cap⟩ := (root_at_base crowded 0 (by decide +kernel)).mp atBase
  rw [common_base_four.2] at cap
  have one : 1 ∈ s := pins (by rw [same_cut_different_pins.2.2.2]; decide +kernel)
  have two : 2 ∈ s := pins (by rw [same_cut_different_pins.2.2.2]; decide +kernel)
  have three : 3 ∈ s := pins (by rw [same_cut_different_pins.2.2.2]; decide +kernel)
  have four : 4 ∈ s := pins (by rw [same_cut_different_pins.2.2.2]; decide +kernel)
  have privateEdge : (5,6) ∈ Pivot.drop crowded [0] := by decide +kernel
  rcases hit (5,6) privateEdge with five | six
  · have sub : ({1,2,3,4,5} : Finset Nat) ⊆ s := by simp [Finset.insert_subset_iff,one,two,three,four,five]
    have atLeast := Finset.card_le_card sub
    have card : ({1,2,3,4,5} : Finset Nat).card = 5 := by decide +kernel
    omega
  · have sub : ({1,2,3,4,6} : Finset Nat) ⊆ s := by simp [Finset.insert_subset_iff,one,two,three,four,six]
    have atLeast := Finset.card_le_card sub
    have card : ({1,2,3,4,6} : Finset Nat).card = 5 := by decide +kernel
    omega

theorem opposite_ties_same_base :
    solveArticulated (balanced,4) = true ∧ solveArticulated (crowded,4) = false := by
  constructor
  · apply (solve_articulated_exact _).mpr
    refine ⟨{1,2,4,5},?_,by decide +kernel⟩
    unfold edgeCover balanced lobes triangleLeft triangleRight
    decide +kernel
  · exact Bool.eq_false_iff.mpr fun yes => crowded_not_within ((solve_articulated_exact _).mp yes)

theorem crowded_extra_one_and_no_tie_search :
    solveArticulated (crowded,5) = true ∧
      (solveArticulatedMeasured (crowded,5)).2 = (solveFactoredMeasured (lobes,5)).2 := by
  constructor
  · exact (solve_articulated_exact _).mpr
      (root_include (v := 0) (by decide +kernel) (by rw [common_base_four.2]; decide))
  · have visit := at_root_off_base_nodes crowded 0 5 (by rw [common_base_four.2]; decide)
    rw [same_cut_different_pins.2.1] at visit
    simpa only [solveArticulatedMeasured,Prod.fst,Prod.snd,cut_detected_connected_controls.2.2.2,Option.elim] using visit

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.DoubleCover.Branch.SurplusFold.FactoredSearch.Articulation
