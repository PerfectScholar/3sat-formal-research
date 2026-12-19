import ResidualChoiceFrontierMajorityValueSplitTerminalCut

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut

open Merge (Edges Walk)
open SignedSharing (Form rowHolds)

def parallelPaths (n : Nat) : Query := ((List.range n).map fun i => (i+2,0,1),0,1)

theorem parallelPaths_sat (n : Nat) : Pinned (parallelPaths n) := by
  refine ⟨fun v => v != 1,?_,rfl,rfl⟩
  intro r present
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
  exact .inl (by simp)

private theorem parallel_edges {n i : Nat} (within : i < n) :
    (0,i+2) ∈ support (parallelPaths n).1 ∧ (1,i+2) ∈ support (parallelPaths n).1 := by
  have row : (i+2,0,1) ∈ (parallelPaths n).1 := List.mem_map.mpr ⟨_,List.mem_range.mpr within,rfl⟩
  have two : 1 ≠ i+2 := by omega
  have direct : ((0,i+2) : Nat × Nat) ∈ rowEdges (i+2,0,1) := by simp [rowEdges,edge]
  have back : ((1,i+2) : Nat × Nat) ∈ rowEdges (i+2,0,1) := by
    simp [rowEdges,edge]
  have membership {e : Nat × Nat} (fromRow : e ∈ rowEdges (i+2,0,1))
      (distinct : (e.1 != e.2) = true) : e ∈ support (parallelPaths n).1 :=
    List.mem_dedup.mpr (List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,row,fromRow⟩,distinct⟩)
  exact ⟨membership direct (by simp),membership back (bne_iff_ne.mpr two)⟩

private theorem parallel_separates {n i : Nat} {marks : Edges} (within : i < n) (cut : Cut (parallelPaths n) marks) :
    (0,i+2) ∈ marks ∨ (1,i+2) ∈ marks := by
  by_cases chosen : (0,i+2) ∈ marks
  · exact .inl chosen
  · refine .inr ?_
    by_contra no
    have edgeA := mem_remove.mpr ⟨(parallel_edges within).1,chosen⟩
    have edgeB := mem_remove.mpr ⟨(parallel_edges within).2,no⟩
    have first : Walk (remove (support (parallelPaths n).1) marks) 0 (i+2) :=
      Relation.ReflTransGen.single (.inl edgeA)
    exact cut.2.2 (first.tail (.inr edgeB))

theorem parallelPaths_cut_lower {n : Nat} {marks : Edges} (cut : Cut (parallelPaths n) marks) : n ≤ marks.length := by
  let pick (i : Nat) := if ((0,i+2) : Nat × Nat) ∈ marks then (0,i+2) else (1,i+2)
  have first (i : Nat) : (pick i).2 = i+2 := by
    unfold pick
    split <;> rfl
  have used (i : Nat) (hi : i < n) : pick i ∈ marks := by
    unfold pick
    split
    · assumption
    · exact (parallel_separates hi cut).resolve_left (by assumption)
  have injection : Set.InjOn pick (↑(Finset.range n) : Set Nat) := by
    intro i _ j _ same
    have second := congrArg Prod.snd same
    rw [first i,first j] at second
    omega
  have smaller := Finset.card_le_card_of_injOn pick
    (s := Finset.range n) (t := marks.toFinset)
    (fun i hi => List.mem_toFinset.mpr (used i (Finset.mem_range.mp hi))) injection
  simpa only [Finset.card_range] using smaller.trans (List.toFinset_card_le marks)

theorem parallelPaths_declines {n : Nat} (large : 3 ≤ n) : decide (parallelPaths n) = none := by
  let q := parallelPaths n
  let g := component (support q.1) q.2.1
  have no : finds q g = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨marks,live,passed⟩ := List.any_eq_true.mp h
    have details := (candidates_exact g marks).mp live
    obtain ⟨allowed,apart⟩ := (tests_exact q g marks).mp passed
    have cut : Cut q marks := ⟨fun _ used => component_subset _ _ (details.1 used),allowed,
      fun route => apart (root_walk.mp route)⟩
    have lower := parallelPaths_cut_lower cut
    have upper := details.2
    omega
  have outside : oneException g = false := by
    apply Bool.eq_false_iff.mpr
    intro cover
    have yes := finds_complete cover (parallelPaths_sat n)
    rw [no] at yes
    contradiction
  change decideView q g = none
  simp [decideView,no,outside]

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut
