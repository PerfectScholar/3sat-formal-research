import ResidualChoiceFrontierMajorityValueSplitTerminalCutOptionFrontierDominanceTrace

namespace CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint

open Merge (Edges)

set_option maxHeartbeats 1000000

def actualCut (cap n : Nat) : State := prefixRun cap (0,1) [] (front n) (back n)

private theorem cut_scope {cap n : Nat} {gs : List Edges} (hit : (actualCut cap n).2 = some gs) :
    live n ⊆ frontier (0,1) (actualCut cap n) := by
  have seen := (prefixRun_represents hit).1
  have remaining : (actualCut cap n).1.2 = back n := prefixRun_waiting .. 
  intro x used
  apply mem_boundary.mpr
  rw [remaining]
  rcases mem_boundary.mp used with p | p | ⟨earlier,later⟩
  · exact .inl p
  · exact .inr (.inl p)
  · exact .inr (.inr ⟨seen (List.mem_append_right (graphNames []) earlier),later⟩)

private theorem reproject {keep actual : List Nat} (scope : keep ⊆ actual) (g : Edges) :
    project keep (project actual g) = project keep g :=
  project_canonical.mpr (agrees_smaller (project_exact actual g) scope)

theorem operational_state_lower {cap n : Nat} {gs : List Edges} (hit : (actualCut cap n).2 = some gs) :
    2^n ≤ gs.length := by
  have repr := prefixRun_represents hit
  have scope := cut_scope hit
  change live n ⊆ frontier (0,1) (prefixRun cap (0,1) [] (front n) (back n)) at scope
  let normalized := gs.map (project (live n))
  have inside : normalized ⊆ family n := by
    intro g seen
    obtain ⟨old,used,rfl⟩ := List.mem_map.mp seen
    obtain ⟨full,⟨⟨selected,valid,rfl⟩,_⟩,rfl⟩ := repr.2.1 old used
    rw [reproject scope]
    exact family_contains_every_selection valid
  have covers : ∀ g ∈ family n, ∃ h ∈ normalized, h ⊆ g := by
    intro g used
    obtain ⟨selected,valid,separated,rfl⟩ := family_every_member n used
    obtain ⟨h,existsH,weaker⟩ := repr.2.2 selected ⟨⟨selected,valid,rfl⟩,separated⟩
    refine ⟨project (live n) h,List.mem_map_of_mem existsH,?_⟩
    rw [← reproject scope selected]
    exact project_included_iff.mpr (fun _ _ _ _ path => walk_mono weaker path)
  simpa only [normalized,List.length_map] using representatives_lower inside covers

theorem operational_cap_lower {cap n : Nat} {gs : List Edges} (hit : (actualCut cap n).2 = some gs) :
    2^n ≤ cap :=
  (operational_state_lower hit).trans (prefixRun_count hit)

theorem cut_declines {cap n : Nat} (short : cap < 2^n) : (actualCut cap n).2 = none := by
  cases hit : (actualCut cap n).2 with
  | none => rfl
  | some gs => exact (Nat.not_lt_of_ge (operational_cap_lower hit) short).elim

private theorem failed_step {cap : Nat} {pins : Ports.Ends} {s : State} (hit : s.2 = none) :
    (reducedTick minimal cap pins s).2 = none := by
  cases next : (reducedTick minimal cap pins s).2 with
  | none => rfl
  | some gs =>
    obtain ⟨raw,mid,_⟩ := reduceStore_some next
    obtain ⟨prior,was⟩ := tick_some mid
    rw [hit] at was
    contradiction

theorem failed_prefix_persists {cap : Nat} {pins : Ports.Ends} {s : State}
    (hit : s.2 = none) (more : Nat) :
    (((reducedTick minimal cap pins)^[more]) s).2 = none := by
  induction more with
  | zero => exact hit
  | succ more ih =>
    rw [Function.iterate_succ_apply']
    exact failed_step ih

theorem actual_solver_declines {cap n : Nat} (short : cap < 2^n) :
    Dominance.solve cap (input n) = none := by
  unfold Dominance.solve reducedSolve
  rw [snapshot_exact]
  have sizes : (front n ++ back n).length = (back n).length + (front n).length := by
    simp [List.length_append,Nat.add_comm]
  unfold reducedRun
  change (((reducedTick minimal cap (0,1))^[(front n ++ back n).length])
    (initial cap ((0,1),[],front n ++ back n))).2.map _ = _
  rw [sizes,Function.iterate_add_apply]
  change (((reducedTick minimal cap (0,1))^[(back n).length]) (actualCut cap n)).2.map _ = _
  rw [failed_prefix_persists (cut_declines short)]
  rfl

end CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit.TerminalCut.Options.Frontier.Dominance.Checkpoint
