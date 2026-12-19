import ResidualColourPairedRetractionRecovery

namespace CanonicalResidual.ColourApexFold.CrownSideThreshold

open Site
open PairedRetraction.Regularized (TwoNeighbours)

set_option maxHeartbeats 750000

theorem wrapped_two_neighbours {g : Graph} (scope : PairQuotient.ScopedEdges g) : TwoNeighbours (wrapped g) := by
  have sourcePair {a b : Site} (inside : (a,b) ∈ graphEdges g) : name a ∈ (wrapped g).1 ∧ name b ∈ (wrapped g).1 :=
    ⟨List.mem_map_of_mem (graph_edge_live scope inside).1,List.mem_map_of_mem (graph_edge_live scope inside).2⟩
  have near {a b : Site} (inside : (a,b) ∈ graphEdges g ∨ (b,a) ∈ graphEdges g) :
      name b ∈ (wrapped g).1 ∧ adjacent (wrapped g) (name a) (name b) = true :=
    ⟨inside.elim (fun edge => (sourcePair edge).2) (fun edge => (sourcePair edge).1),adjacent_sites.mpr inside⟩
  have two {a b c : Site} (distinct : b ≠ c)
      (first : (a,b) ∈ graphEdges g ∨ (b,a) ∈ graphEdges g)
      (second : (a,c) ∈ graphEdges g ∨ (c,a) ∈ graphEdges g) :
      ∃ x ∈ (wrapped g).1,∃ y ∈ (wrapped g).1,x ≠ y ∧ adjacent (wrapped g) (name a) x = true ∧
        adjacent (wrapped g) (name a) y = true :=
    ⟨name b,(near first).1,name c,(near second).1,fun same => distinct (name_injective same),(near first).2,(near second).2⟩
  have path {v : Nat} (hv : v ∈ g.1) {i : Rule} {a b : Site} (h : (a,b) ∈ pathEdges v i) :
      (a,b) ∈ graphEdges g := edge_cases.mpr (.inr (.inl ⟨v,hv,i,h⟩))
  have both (c : Hue) : ∃ a b : Hue,a ≠ b ∧ c ≠ a ∧ c ≠ b := by fin_cases c <;> decide
  intro x live
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp live
  rcases List.mem_append.mp hs with fixed | interior
  · rcases List.mem_append.mp fixed with anchors | stems
    · have anchorSite := anchor_sites_iff.mp anchors
      cases s with
      | anchor c =>
        obtain ⟨a,b,off,ac,bc⟩ := both c
        exact two (fun eq => off (Site.anchor.inj eq))
          ((shell_anchor_ne ac).imp (fun h => edge_cases.mpr (.inl h)) (fun h => edge_cases.mpr (.inl h)))
          ((shell_anchor_ne bc).imp (fun h => edge_cases.mpr (.inl h)) (fun h => edge_cases.mpr (.inl h)))
      | _ => exact anchorSite.elim
    · have stemSite := stem_sites_iff.mp stems
      cases s with
      | stem c =>
        obtain ⟨a,b,off,ac,bc⟩ := both c
        exact two (fun eq => off (Site.anchor.inj eq)) (.inl (edge_cases.mpr (.inl (shell_stem_anchor.mpr ac))))
          (.inl (edge_cases.mpr (.inl (shell_stem_anchor.mpr bc))))
      | _ => exact stemSite.elim
  · obtain ⟨v,hv,eq | eq | ⟨i,eq | eq⟩⟩ := interior_site_cases.mp interior
    all_goals rw [eq]
    · exact two (b := middleR v 0) (c := middleR v 1)
        (fun same => (by decide : (0 : Rule) ≠ 1) (Site.middleR.inj same).2)
        (.inl (path hv (i := 0) (by simp [pathEdges]))) (.inl (path hv (i := 1) (by simp [pathEdges])))
    · exact two (b := middleL v 0) (c := middleL v 1)
        (fun same => (by decide : (0 : Rule) ≠ 1) (Site.middleL.inj same).2)
        (.inr (path hv (i := 0) (by simp [pathEdges]))) (.inr (path hv (i := 1) (by simp [pathEdges])))
    · exact two (b := left v) (c := middleL v i) (by intro bad; cases bad)
        (.inr (path hv (i := i) (by simp [pathEdges]))) (.inl (path hv (i := i) (by simp [pathEdges])))
    · exact two (b := middleR v i) (c := right v) (by intro bad; cases bad)
        (.inr (path hv (i := i) (by simp [pathEdges]))) (.inl (path hv (i := i) (by simp [pathEdges])))

end CanonicalResidual.ColourApexFold.CrownSideThreshold

namespace CanonicalResidual.ColourApexFold.PairedRetraction.Regularized

open Cslib.Logic.PL Cslib.Complexity
open WideRelativeCompletion.PairCompatibility.ObservedColour (compactAttack)

private theorem threshold_layout (f : CNF Nat) : Layout (CrownSideThreshold.thresholdInput f).1 (CrownSideThreshold.thresholdInput f).2 :=
  ⟨CrownSideThreshold.region_live _,CrownSideThreshold.wrapped_two_neighbours (SquareParityPadding.fromStandard_scoped _)⟩

private theorem threshold_region_nonempty (f : CNF Nat) :
    CrownSideRegularize.start ∈ (CrownSideThreshold.thresholdInput f).2 :=
  List.mem_map_of_mem (List.mem_append_left _ (CrownSideThreshold.stem_sites_iff.mpr trivial))

set_option maxRecDepth 6000 in
attribute [local irreducible] CrownSideThreshold.thresholdInput PairedRetraction.discover CrownSideRegularize.build in
theorem observed_pairs_exact (f : CNF Nat) (e : Edge) :
    e ∈ (request (CrownSideThreshold.thresholdInput f).1 (CrownSideThreshold.thresholdInput f).2).2 ↔
      ∃ v ∈ (CrownSideThreshold.thresholdInput f).2,e = pairFor v :=
  discovery_exact (e := e) (threshold_layout f)

theorem observed_source_recovered (f : CNF Nat) : ∃ code : Nat → Nat,Function.Injective code ∧
    (∀ x,x ∈ (strippedObserved f).1 ↔ ∃ w ∈ (CrownSideThreshold.thresholdInput f).1.1,x = code w) ∧
    (∀ a ∈ (CrownSideThreshold.thresholdInput f).1.1,∀ b ∈ (CrownSideThreshold.thresholdInput f).1.1,
      adjacent (strippedObserved f) (code a) (code b) = adjacent (CrownSideThreshold.thresholdInput f).1 a b) :=
  strip_recovers_source (threshold_layout f) (threshold_region_nonempty f)

theorem observed_source_count (f : CNF Nat) :
    (strippedObserved f).1.length = (CrownSideThreshold.thresholdInput f).1.1.dedup.length :=
  strip_recovers_count (threshold_layout f) (threshold_region_nonempty f)

theorem observed_strictly_smaller (f : CNF Nat) :
    (strippedObserved f).1.length < (CrownSideRegularize.observedInput f).1.1.length :=
  strip_strictly_smaller (threshold_layout f) (threshold_region_nonempty f)

end CanonicalResidual.ColourApexFold.PairedRetraction.Regularized
