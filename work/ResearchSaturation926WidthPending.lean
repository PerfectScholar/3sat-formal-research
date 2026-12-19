import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationTrajectory
import ResidualProbeSharedSeedPairCoverEliminateInterfaceOrderObstruction

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CanonicalResidual.SemanticSupport
open SignedPropagationSubstitution (signedValue)
open CoverEliminate.Order.Interface (Clique clique_blocks_schedule schedule_valid)
open CoverEliminate.Order.Blocks (Together)

set_option maxHeartbeats 12500000
set_option maxRecDepth 53000
attribute [local irreducible] learn Alias.find Tables.decide

private theorem both_values {b : Batch} (ready : Ready b) {ws : List Names}
    (all : ws.all (checks b) = true)
    (vary : ∀ l : Literal Nat, l.1 ∈ Closure.names b →
      ws.any (fun a => a.contains l.1 == !l.2) = true) : learn b = [] := by
  by_contra h
  obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨a,ha,opposite⟩ := List.any_eq_true.mp (vary l (Closure.learned_names ready hl))
  have pinned := learns_only_fixed (model_of_check (List.all_eq_true.mp all a ha)) hl
  have clash : l.2 = !l.2 := pinned.symm.trans (beq_iff_eq.mp opposite)
  have differs (bit : Bool) : bit ≠ !bit := by cases bit <;> decide
  exact differs l.2 clash

private theorem no_pair {b : Batch} (ready : Ready b) {ws : List Names}
    (all : ws.all (checks b) = true)
    (separate : ∀ (p : Link), p.1 ∈ Closure.names b → p.2.1 ∈ Closure.names b → p.2.1 < p.1 →
      ws.any (fun a => a.contains p.1 != signedValue (a.contains p.2.1) p.2.2) = true) :
    Alias.find b = none := by
  cases found : Alias.find b with
  | none => rfl
  | some p =>
    obtain ⟨u,v⟩ := find_names found
    obtain ⟨order,sound⟩ := find_sound ready.1 found
    obtain ⟨a,ha,diff⟩ := List.any_eq_true.mp (separate p u v order)
    have h := sound a.contains (model_of_check (List.all_eq_true.mp all a ha))
    unfold Holds at h
    rw [h] at diff
    simp at diff

private theorem vary_mid (l : Literal Nat) (h : l.1 ∈ Closure.names (merged true)) :
    stopWords.any (fun a => a.contains l.1 == !l.2) = true := by
  have bound : (Closure.names (merged true)).all (fun v => Decidable.decide (v < 6 ∧ v ≠ 4)) = true := by
    decide +kernel
  have test : (List.finRange 6).all (fun v => [false,true].all (fun bit =>
      if v.val = 4 then true else stopWords.any (fun a => a.contains v.val == !bit))) = true := by
    decide +kernel
  have facts := of_decide_eq_true (List.all_eq_true.mp bound _ h)
  have result := checked_bits (checked_indices test ⟨l.1,facts.1⟩) l.2
  simpa only [ite_eq_right facts.2] using result

private theorem stop_mid : next (merged true) = none := by
  have all : stopWords.all (checks (merged true)) = true := by decide +kernel
  have noUnit := both_values (mid_ready true) all vary_mid
  have apart : (List.finRange 6).all (fun u => (List.finRange 6).all (fun v =>
      [false,true].all (fun flip => if u.val ≠ 4 ∧ v.val ≠ 4 ∧ v < u then
        stopWords.any (fun a => a.contains u.val != signedValue (a.contains v.val) flip) else true))) = true := by
    decide +kernel
  have bound : (Closure.names (merged true)).all (fun v => Decidable.decide (v < 6 ∧ v ≠ 4)) = true := by
    decide +kernel
  have noEq := no_pair (mid_ready true) all (fun p u v h => by
    have hu := of_decide_eq_true (List.all_eq_true.mp bound _ u)
    have hv := of_decide_eq_true (List.all_eq_true.mp bound _ v)
    have result := checked_bits (checked_indices (checked_indices apart ⟨p.1,hu.1⟩) ⟨p.2.1,hv.1⟩) p.2.2
    change (if p.1 ≠ 4 ∧ p.2.1 ≠ 4 ∧ p.2.1 < p.1 then
      stopWords.any (fun a => a.contains p.1 != signedValue (a.contains p.2.1) p.2.2) else true) =
        true at result
    exact (ite_eq_left (And.intro hu.2 (And.intro hv.2 h))) ▸ result)
  exact (next_none _).mpr ⟨noUnit,noEq⟩

private theorem stop_final : next resolved = none := by
  have ready : Ready resolved := next_resolves ▸ (compact_spec (mid_ready false)).1
  have all : finalWords.all (checks resolved) = true := by decide +kernel
  have bound : (Closure.names resolved).all (fun v => Decidable.decide (v < 4)) = true := by decide +kernel
  have test : (List.finRange 4).all (fun v => [false,true].all (fun bit =>
      finalWords.any (fun a => a.contains v.val == !bit))) = true := by
    decide +kernel
  have apart : (List.finRange 4).all (fun u => (List.finRange 4).all (fun v =>
      [false,true].all (fun flip => if v < u then
        finalWords.any (fun a => a.contains u.val != signedValue (a.contains v.val) flip) else true))) = true := by
    decide +kernel
  exact (next_none _).mpr
    ⟨both_values ready all (fun l h =>
      checked_bits (checked_indices test ⟨l.1,of_decide_eq_true (List.all_eq_true.mp bound _ h)⟩) l.2),
      no_pair ready all (fun p u v h => by
        have result := checked_bits (checked_indices
          (checked_indices apart ⟨p.1,of_decide_eq_true (List.all_eq_true.mp bound _ u)⟩)
          ⟨p.2.1,of_decide_eq_true (List.all_eq_true.mp bound _ v)⟩) p.2.2
        change (if p.2.1 < p.1 then finalWords.any
          (fun a => a.contains p.1 != signedValue (a.contains p.2.1) p.2.2) else true) = true at result
        exact (ite_eq_left h) ▸ result)⟩

theorem control_reawakens_units :
    learn (sample false) = [] ∧ next (sample false) = some (merged false) ∧
      learn (merged false) ≠ [] ∧ next (merged false) = some resolved ∧ close (sample false) = resolved := by
  have first : next (sample false) = some (merged false) := by
    simp [next_empty (quiet_at_start false),first_found,first_merge]
  have second : next (merged false) = some resolved := by rw [next_compact reawakened,next_resolves]
  exact ⟨quiet_at_start false,first,reawakened,second,
    close_of_two first second stop_final (by decide +kernel)⟩

private theorem base_compact (r : Bool) : compact (sample r) = sample r := by
  simp [compact,quiet_at_start,FloodClosure.collision]

private theorem base_close (r : Bool) : Closure.close (sample r) = sample r := by
  have quiet : learn (compact (sample r)) = [] := by rw [base_compact,quiet_at_start]
  exact (Closure.close_of_one_more (batch := sample r) quiet).trans (base_compact r)

private theorem one_nonbinary : binary one = none := by decide +kernel

private theorem blocked_summaries {b : Batch} (used : one ∈ b.2) : binaryFinish b = none := by
  have here : binary one ∈ b.2.map binary := List.mem_map_of_mem used
  rw [one_nonbinary] at here
  have no : ¬ (b.2.map binary).all Option.isSome = true := by
    intro yes
    have blocked := List.all_eq_true.mp yes none here
    cases blocked
  simp [binaryFinish,Context.finish,no]

private theorem erase_prices (b : Batch) : CoverEliminate.Scope.erase (prices b) =
    b.1.map clauseScope ++ b.2.map Prod.fst := by
  simp [CoverEliminate.Scope.erase,prices,List.map_map,Function.comp_def,clauseTable,penalty,CoverEliminate.tableOf]

private theorem obstruction {b : Batch} (same : b.1 = exterior) (used : one ∈ b.2) :
    Tables.decide 1 2 b = none := by
  let sources : List Names := [[0,5],[1,5],[2,5],[0,1,2]]
  let labels : Names := [0,1,2,5]
  have data : sources = exterior.map clauseScope ++ [one.1] := by decide +kernel
  have sub : sources ⊆ CoverEliminate.Scope.erase (prices b) := by
    intro r hr
    rw [data] at hr
    rw [erase_prices,same]
    rcases List.mem_append.mp hr with base | table
    · exact List.mem_append_left _ base
    · obtain rfl := List.mem_singleton.mp table
      exact List.mem_append_right _ (List.mem_map_of_mem used)
  have complete : labels.all (fun x => labels.all (fun y =>
      sources.any (fun s => s.contains x && s.contains y))) = true := by decide +kernel
  have clique : Clique (CoverEliminate.Scope.erase (prices b)) labels := by
    refine ⟨by decide,?_⟩
    intro x hx y hy
    obtain ⟨s,hs,xy⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp complete x hx) y hy)
    simp only [Bool.and_eq_true,List.contains_iff_mem] at xy
    exact ⟨s,sub hs,xy.1,xy.2⟩
  have w : CoverEliminate.Order.Interface.schedule 1 2 (CoverEliminate.Scope.erase (prices b)) = none := by
    cases h : CoverEliminate.Order.Interface.schedule 1 2 (CoverEliminate.Scope.erase (prices b)) with
    | none => rfl
    | some order => exact (clique_blocks_schedule (by decide : 2 + 1 < labels.length)
        clique (schedule_valid h)).elim
  simp [Tables.decide,blocked_summaries used,CoverEliminate.Order.Interface.solve,w]

private theorem root_declines (released : Bool) : Tables.decide 1 2 (sample released) = none :=
  obstruction rfl (by simp [sample])

private theorem mid_declines (released : Bool) : Tables.decide 1 2 (merged released) = none :=
  obstruction rfl (by simp [merged])

private theorem final_accepts : Tables.decide 1 2 resolved = some true := by
  have ready : Ready resolved := next_resolves ▸ (compact_spec (mid_ready false)).1
  have b := blocked_summaries (b := resolved) (by simp [resolved])
  have schedule : (CoverEliminate.Order.Interface.schedule 1 2 (CoverEliminate.Scope.erase (prices resolved))).isSome =
      true := by
    rw [erase_prices]
    change (CoverEliminate.Order.Interface.schedule 1 2 [[3,3],[3,3],[0,1,2]]).isSome = true
    decide +kernel
  have available : (Tables.decide 1 2 resolved).isSome = true := by
    simpa only [Tables.decide,b,CoverEliminate.Order.Interface.solve_available] using schedule
  obtain ⟨got,found⟩ := Option.isSome_iff_exists.mp available
  have model : Model resolved ([0] : Names).contains := model_of_check (by decide +kernel)
  have yes := (Tables.decide_exact ready found).mpr ⟨_,model⟩
  exact found.trans (congrArg some yes)

private theorem close_after_merge : close (merged false) = resolved :=
  close_of_one (b := merged false) (a := resolved) control_reawakens_units.2.2.2.1 stop_final

theorem alternating_rescues_width_two :
    Alias.decide 1 2 (sample false) = none ∧ decide 1 2 (sample false) = some true := by
  constructor
  · simp only [Alias.decide,root_declines,Option.orElse_none,base_compact,Alias.afterFirst,base_close,
      Alias.atClosure,Alias.withAlias,first_found,Option.bind_some,first_merge,mid_declines]
  · simp only [decide,root_declines,Option.orElse_none,base_compact,afterFirst,base_close,atClosure,withAliases,
      first_found,Option.bind_some,first_merge,afterMerge,mid_declines,close_after_merge,final_accepts]

theorem one_released_phase_blocks_width_two :
    close (sample true) = merged true ∧
      decide 1 2 (sample true) = none ∧ (∃ a, Model (sample true) a) := by
  have first : next (sample true) = some (merged true) := by
    simp [next_empty (quiet_at_start true),first_found,first_merge]
  have fixed : close (merged true) = merged true := by
    unfold close
    have frozen (n : Nat) : tick^[n+1] (false,merged true) = (true,merged true) := by
      induction n with
      | zero => simp [tick,stop_mid]
      | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
    rw [frozen]
  refine ⟨close_of_one first stop_mid,?_,?_⟩
  · simp only [decide,root_declines,Option.orElse_none,base_compact,afterFirst,base_close,atClosure,withAliases,
      first_found,Option.bind_some,first_merge,afterMerge,mid_declines,fixed]
  · exact ⟨([0] : Names).contains,model_of_check (by decide +kernel)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

