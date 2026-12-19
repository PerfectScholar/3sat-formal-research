import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCheckA
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCheckB
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCheckC
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCheckD
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCheckE
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderCount
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderBudget
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderBuild
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderGeometry
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderPair
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderPrior

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples

open TwinQuotient (WeightedQuery)
open CoverEliminate.SharedDemand.Intersection
open CoverEliminate.SharedDemand.Intersection.Scheduled

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
set_option Elab.async false

attribute [local irreducible] Held.schedule Held.privateOrder Held.atHub Interface.schedule
attribute [local irreducible] HeldPortfolio.selection HeldPortfolio.heldPlain InterfacePortfolio.selection
attribute [local irreducible] InterfacePortfolio.plain Scheduled.tables Order.answer
attribute [local irreducible] CoverEliminate.SharedDemand.build Scheduled.decidePlan
attribute [local irreducible] HeldPortfolio.run HeldPortfolio.decidePlan InterfacePortfolio.run InterfacePortfolio.decidePlan

private theorem checks : (Scope.names scopes).all singleCheck = true := by
  have names : Scope.names scopes =
      [0,2,46,14] ++ [54,10,52,50] ++ [6,34,12,26] ++ [44,48,4,8] ++ [28,30,24,32] := by
    decide +kernel
  simp only [names,List.all_append,checkA,checkB,checkC,checkD,checkE,Bool.and_true]

theorem all_single_deletions_connected :
    ∀ v ∈ Scope.names scopes,
      ∃ seen, SeparatorWitness.Tied (Blocks.supportEdges (Held.projected [v] scopes)) seen ∧
        seen ⊆ Scope.names (Held.projected [v] scopes) ∧
        Scope.names (Held.projected [v] scopes) ⊆ seen := by
  intro v hv
  exact span_valid (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks v hv)).1

private theorem mountedFull {ss : Scope.Scopes} {v : Nat}
    (spanning : ∃ seen, SeparatorWitness.Tied (Blocks.supportEdges (Held.projected [v] ss)) seen ∧
      seen ⊆ Scope.names (Held.projected [v] ss) ∧ Scope.names (Held.projected [v] ss) ⊆ seen) :
    (ss.filter fun row => !(Held.privateOf [v] row).isEmpty) ∈ Held.blocks [v] ss := by
  obtain ⟨seen,connected,inside,cover⟩ := spanning
  obtain ⟨part,here,complete⟩ :=
    SeparatorWitness.tied_part (List.nodup_dedup _) connected inside
  have mount : Held.mount [v] ss part = ss.filter (fun row => !(Held.privateOf [v] row).isEmpty) := by
    apply List.filter_congr
    intro row hr
    by_cases empty : Held.privateOf [v] row = []
    · simp [empty]
    · have contains : (Held.privateOf [v] row).all part.contains = true := by
        apply List.all_eq_true.mpr
        intro x hx
        have used := Scope.mem_names.mpr
          ⟨Held.privateOf [v] row,List.mem_map_of_mem (f := Held.privateOf [v]) hr,hx⟩
        exact List.contains_iff_mem.mpr (complete (cover used))
      simp [contains]
  exact mount ▸ List.mem_map_of_mem (f := Held.mount [v] ss) here

private theorem allOffersFail {ss : Scope.Scopes}
    (witness : ∀ v ∈ Scope.names ss,
      ∃ b ∈ Held.blocks [v] ss, Held.repair [v] 3 b = none) :
    Held.schedule 3 ss = none := by
  rw [Held.schedule,List.findSome?_eq_none_iff]
  intro v hv
  obtain ⟨b,hb,fails⟩ := witness v hv
  have unavailable : Held.privateOrder [v] 3 ss = none := by
    cases h : Held.privateOrder [v] 3 ss with
    | none => rfl
    | some _ =>
      have flag : (Held.privateOrder [v] 3 ss).isSome = true := by simp only [h,Option.isSome_some]
      have success := (Held.privateOrder_ready [v] 3 ss).mp flag b hb
      simp only [fails,Option.isSome_none,Bool.false_eq_true] at success
  simp only [Held.atHub,unavailable,Option.map_none,ite_self]

theorem singleton_stalls : Held.schedule 3 scopes = none := by
  apply allOffersFail
  intro v hv
  exact ⟨keptRows v,mountedFull (all_single_deletions_connected v hv),
    of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp checks v hv)).2⟩

private theorem query_shape (limit : Nat) : (query limit).1.1 = edges := rfl

attribute [local irreducible] scopes plan query

private theorem held_stalls : HeldPortfolio.selection 3 edges plan = none := by
  simp only [HeldPortfolio.selection,HeldPortfolio.heldPlain,block_stalls,scopeMatches,singleton_stalls,
    Option.orElse_none,Option.map_none]

private theorem cached_pair : InterfacePortfolio.selection 2 3 edges plan = some (none,orderedPivots) := by
  simp only [InterfacePortfolio.selection,InterfacePortfolio.plain,held_stalls,scopeMatches,pair_selected,
    Option.orElse_none,Option.map_some]

private theorem held_fallback {q : WeightedQuery} {p : CoverSeparator.Plan}
    (built : CoverEliminate.SharedDemand.build 0 q = some p)
    (picked : HeldPortfolio.selection 3 q.1.1 p = none) :
    HeldPortfolio.run 0 3 q = Scheduled.decidePlan 0 3 q p := by
  simp only [HeldPortfolio.run,built,Option.elim_some,HeldPortfolio.decidePlan,picked]

theorem held_run_stalls : HeldPortfolio.run 0 3 (query 10) = none := by
  have picked : HeldPortfolio.selection 3 (query 10).1.1 plan = none :=
    (congrArg (fun g => HeldPortfolio.selection 3 g plan) (query_shape 10)).trans held_stalls
  exact (held_fallback (q := query 10) (p := plan) build_high picked).trans scheduled_stalls

private theorem pair_run_of_selection {q : WeightedQuery} {p : CoverSeparator.Plan} {order : List Nat}
    (built : CoverEliminate.SharedDemand.build 0 q = some p)
    (picked : InterfacePortfolio.selection 2 3 q.1.1 p = some (none,order)) :
    ∃ b, InterfacePortfolio.run 2 0 3 q = some b := by
  have route := InterfacePortfolio.selection_valid (k := 2) (width := 3) (g := q.1.1) (p := p) picked
  obtain ⟨b,replay⟩ := route.answer (limit := q.2)
    (ts := Scheduled.tables 0 q p none) (tables_scope 0 q p none)
  exact ⟨b,by
    simpa only [InterfacePortfolio.run,built,Option.elim_some,InterfacePortfolio.decidePlan,picked] using replay⟩

private theorem pair_run_available (limit : Nat)
    (built : CoverEliminate.SharedDemand.build 0 (query limit) = some plan) :
    ∃ b, InterfacePortfolio.run 2 0 3 (query limit) = some b := by
  have picked : InterfacePortfolio.selection 2 3 (query limit).1.1 plan = some (none,orderedPivots) :=
    (congrArg (fun g => InterfacePortfolio.selection 2 3 g plan) (query_shape limit)).trans cached_pair
  exact pair_run_of_selection (q := query limit) (p := plan) (order := orderedPivots) built picked

theorem pair_run_accepts : InterfacePortfolio.run 2 0 3 (query 10) = some true := by
  obtain ⟨b,out⟩ := pair_run_available 10 build_high
  have yes := (InterfacePortfolio.run_exact (k := 2) (cap := 0) (width := 3) (q := query 10) (b := b) out).mpr
    high_feasible
  simpa only [yes] using out

theorem pair_run_rejects : InterfacePortfolio.run 2 0 3 (query 9) = some false := by
  obtain ⟨b,out⟩ := pair_run_available 9 build_low
  have exactResult := InterfacePortfolio.run_exact (k := 2) (cap := 0) (width := 3) (q := query 9) (b := b) out
  have no : b = false := Bool.eq_false_iff.mpr (fun yes => low_infeasible (exactResult.mp yes))
  simpa only [no] using out

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.CoverEliminate.Order.Interface.Examples
