import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceCutLower

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint

open Merge (Edges)

set_option maxHeartbeats 1500000

theorem lower_with_larger_suffix {cap n : Nat} {tail : Clauses} (inTail : names (back n) ⊆ names tail)
    {states : List Edges} (hit : (prefixRun cap (0,1) [] (front n) tail).2 = some states) :
    2^n ≤ states.length := by
  let cut := prefixRun cap (0,1) [] (front n) tail
  have repr := prefixRun_represents hit
  have waiting : cut.1.2 = tail := prefixRun_waiting ..
  have scope : live n ⊆ frontier (0,1) cut := by
    intro v used
    apply mem_boundary.mpr
    rw [waiting]
    rcases mem_boundary.mp used with high | low | ⟨before,after⟩
    · exact .inl high
    · exact .inr (.inl low)
    · exact .inr (.inr ⟨repr.1 (List.mem_append_right (graphNames []) before),inTail after⟩)
  have reproject (g : Edges) : project (live n) (project (frontier (0,1) cut) g) =
      project (live n) g :=
    project_canonical.mpr (agrees_smaller (project_exact (frontier (0,1) cut) g) scope)
  let normalized := states.map (project (live n))
  have inside : normalized ⊆ family n := by
    intro g used
    obtain ⟨old,recorded,rfl⟩ := List.mem_map.mp used
    obtain ⟨full,⟨⟨selected,valid,rfl⟩,_⟩,rfl⟩ := repr.2.1 old recorded
    rw [reproject]
    exact family_contains_every_selection valid
  have covers : ∀ g ∈ family n, ∃ h ∈ normalized, h ⊆ g := by
    intro g used
    obtain ⟨selected,valid,apart,rfl⟩ := family_every_member n used
    obtain ⟨h,recorded,weaker⟩ := repr.2.2 selected ⟨⟨selected,valid,rfl⟩,apart⟩
    refine ⟨project (live n) h,List.mem_map_of_mem recorded,?_⟩
    rw [← reproject selected]
    exact project_included_iff.mpr (fun _ _ _ _ path => walk_mono weaker path)
  simpa only [normalized,List.length_map] using representatives_lower inside covers

theorem solver_declines_with_larger_suffix {cap n : Nat} {tail : Clauses} {q : Query}
    (ordered : snapshot q = ((0,1),[],front n ++ tail))
    (inTail : names (back n) ⊆ names tail) (short : cap < 2^n) :
    Dominance.solve cap q = none := by
  have failed : (prefixRun cap (0,1) [] (front n) tail).2 = none := by
    cases hit : (prefixRun cap (0,1) [] (front n) tail).2 with
    | none => rfl
    | some states =>
      exact (Nat.not_lt_of_ge ((lower_with_larger_suffix inTail hit).trans (prefixRun_count hit)) short).elim
  unfold Dominance.solve reducedSolve
  rw [ordered]
  have sizes : (front n ++ tail).length = tail.length + (front n).length := by
    simp [List.length_append,Nat.add_comm]
  unfold reducedRun
  change (((reducedTick minimal cap (0,1))^[(front n ++ tail).length])
    (initial cap ((0,1),[],front n ++ tail))).2.map _ = _
  rw [sizes,Function.iterate_add_apply]
  change (((reducedTick minimal cap (0,1))^[tail.length])
    (prefixRun cap (0,1) [] (front n) tail)).2.map _ = _
  rw [failed_prefix_persists failed]
  rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint
