import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationTrajectory
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderObstruction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CoverEliminate.Order.Interface (Clique clique_blocks_schedule schedule_valid)

set_option maxHeartbeats 750000
attribute [local irreducible] Tables.decide

private theorem one_nonbinary : binary one = none := by decide +kernel

theorem blocked_summaries {b : Batch} (used : one ∈ b.2) : binaryFinish b = none := by
  have here : binary one ∈ b.2.map binary := List.mem_map_of_mem used
  rw [one_nonbinary] at here
  have no : ¬ (b.2.map binary).all Option.isSome = true := by
    intro yes
    have blocked := List.all_eq_true.mp yes none here
    cases blocked
  simp [binaryFinish,Context.finish,no]

theorem erase_saved_prices (b : Batch) : CoverEliminate.Scope.erase (prices b) =
    b.1.map clauseScope ++ b.2.map Prod.fst := by
  simp [CoverEliminate.Scope.erase,prices,List.map_map,Function.comp_def,clauseTable,penalty,CoverEliminate.tableOf]

private def sources : List Names := [[0,5],[1,5],[2,5],[0,1,2]]

private def labels : Names := [0,1,2,5]

theorem interface_clique {b : Batch} (same : b.1 = exterior) (used : one ∈ b.2) :
    Clique (CoverEliminate.Scope.erase (prices b)) labels := by
  have data : sources = exterior.map clauseScope ++ [one.1] := by decide +kernel
  have sub : sources ⊆ CoverEliminate.Scope.erase (prices b) := by
    intro r hr
    rw [data] at hr
    rw [erase_saved_prices,same]
    rcases List.mem_append.mp hr with base | table
    · exact List.mem_append_left _ base
    · obtain rfl := List.mem_singleton.mp table
      exact List.mem_append_right _ (List.mem_map_of_mem used)
  have complete : labels.all (fun x => labels.all (fun y =>
      sources.any (fun s => s.contains x && s.contains y))) = true := by decide +kernel
  refine ⟨by decide,?_⟩
  intro x hx y hy
  obtain ⟨s,hs,xy⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp complete x hx) y hy)
  simp only [Bool.and_eq_true,List.contains_iff_mem] at xy
  exact ⟨s,sub hs,xy.1,xy.2⟩

theorem obstruction {b : Batch} (held : Nat) (same : b.1 = exterior) (used : one ∈ b.2) :
    Tables.decide held 2 b = none := by
  have clique := interface_clique same used
  have w : CoverEliminate.Order.Interface.schedule held 2 (CoverEliminate.Scope.erase (prices b)) = none := by
    cases h : CoverEliminate.Order.Interface.schedule held 2 (CoverEliminate.Scope.erase (prices b)) with
    | none => rfl
    | some order => exact (clique_blocks_schedule (by decide : 2 + 1 < labels.length)
        clique (schedule_valid h)).elim
  simp only [Tables.decide,blocked_summaries used,CoverEliminate.Order.Interface.solve,w,Option.bind_none]

theorem root_declines (released : Bool) : Tables.decide 1 2 (sample released) = none :=
  obstruction 1 rfl (by simp [sample])

theorem mid_declines (released : Bool) : Tables.decide 1 2 (merged released) = none :=
  obstruction 1 rfl (by simp [merged])

private def remaining : List Names := [[3,3],[3,3],[0,1,2]]

private theorem remaining_scopes : CoverEliminate.Scope.erase (prices resolved) = remaining := by
  rw [erase_saved_prices]
  rfl

private theorem interface_witness : (CoverEliminate.Order.Interface.atInterface 2 remaining [3]).isSome = true := by
  rw [CoverEliminate.Order.Interface.atInterface_ready]
  change (1 ≤ 2 + 1 ∧ [3] ⊆ CoverEliminate.Scope.names remaining) ∧
    ∀ b ∈ CoverEliminate.Order.Held.blocks [3] remaining,
      (CoverEliminate.Order.Held.repair [3] 2 b).isSome = true
  have names : 3 ∈ CoverEliminate.Scope.names remaining := by decide +kernel
  refine ⟨⟨by decide,fun x hx => (List.mem_singleton.mp hx).symm ▸ names⟩,?_⟩
  have blocks : CoverEliminate.Order.Held.blocks [3] remaining = [[[0,1,2]]] := by
    apply beq_iff_eq.mp
    decide +kernel
  intro b hb
  rw [blocks] at hb
  obtain rfl := List.mem_singleton.mp hb
  have sweep : CoverEliminate.Order.Held.sweep [3] 2 [[0,1,2]] = some [0,1,2] := by
    apply beq_iff_eq.mp
    decide +kernel
  simp only [CoverEliminate.Order.Held.repair,sweep,Option.orElse_some,Option.isSome_some]

theorem resolved_schedule : (CoverEliminate.Order.Interface.schedule 1 2
    (CoverEliminate.Scope.erase (prices resolved))).isSome = true := by
  rw [remaining_scopes]
  cases h : CoverEliminate.Order.Interface.schedule 1 2 remaining with
  | some order => rfl
  | none =>
    have names : 3 ∈ CoverEliminate.Scope.names remaining := by decide +kernel
    have blocks := (CoverEliminate.Order.Interface.schedule_none.mp h) [3] rfl
      (fun x hx => (List.mem_singleton.mp hx).symm ▸ names) (by simp)
    have yes := interface_witness
    rw [blocks] at yes
    contradiction

theorem final_accepts : Tables.decide 1 2 resolved = some true := by
  have ready : Ready resolved := next_resolves ▸ (compact_spec (mid_ready false)).1
  have b := blocked_summaries (b := resolved) (by simp [resolved])
  have available : (Tables.decide 1 2 resolved).isSome = true := by
    simpa only [Tables.decide,b,CoverEliminate.Order.Interface.solve_available] using resolved_schedule
  obtain ⟨got,found⟩ := Option.isSome_iff_exists.mp available
  have model : Model resolved ([0] : Names).contains := model_of_check (by decide +kernel)
  have yes := (Tables.decide_exact ready found).mpr ⟨_,model⟩
  exact found.trans (congrArg some yes)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

