import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderGeometry

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem plain_blocks : Blocks.blocks scopes = [scopes] := by
  have count := two_name_separator.1
  obtain ⟨part,only⟩ : ∃ p, Blocks.groups scopes = [p] := by
    cases h : Blocks.groups scopes with
    | nil => simp [h] at count
    | cons p rest =>
      cases rest with
      | nil => exact ⟨p,rfl⟩
      | cons => simp [h] at count
  rw [Blocks.blocks,only,List.map_singleton]
  congr 1
  apply List.filter_eq_self.mpr
  intro row hr
  have check : scopes.all (fun r => !r.isEmpty) = true := by decide +kernel
  have nonempty : row ≠ [] := by simpa using List.all_eq_true.mp check row hr
  obtain ⟨p,there,sub⟩ := Blocks.each_scope_group hr nonempty
  have equal : p = part := List.mem_singleton.mp (only ▸ there)
  subst p
  have contained : row.all part.contains = true :=
    List.all_eq_true.mpr (fun _ hx => List.contains_iff_mem.mpr (sub hx))
  simp [nonempty,contained]

private theorem plain_repair_stalls : Blocks.repair 3 scopes = none := by decide +kernel

private theorem plain_greedy_stalls : Order.schedule 3 scopes = none := by
  cases h : Order.schedule 3 scopes with
  | none => rfl
  | some order =>
    have failed := plain_repair_stalls
    simp [Blocks.repair,h] at failed

private theorem no_intersections :
    CoverEliminate.SharedDemand.Intersection.candidates
      (CoverEliminate.SharedDemand.requirements edges plan) = [] := rfl

theorem block_stalls : BlockPortfolio.selection 3 edges plan = none := by
  have missing : Blocks.blockSchedule 3 scopes = none := by
    simp [Blocks.blockSchedule,plain_blocks,plain_repair_stalls,Blocks.combine]
  simp [BlockPortfolio.selection,BlockPortfolio.choose,no_intersections,scopeMatches,missing]

theorem scheduled_stalls : Scheduled.decidePlan 0 3 (query 10) plan = none := by
  simp [Scheduled.decidePlan,Scheduled.selection,Scheduled.choose,query,no_intersections,
    scopeMatches,plain_greedy_stalls]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
