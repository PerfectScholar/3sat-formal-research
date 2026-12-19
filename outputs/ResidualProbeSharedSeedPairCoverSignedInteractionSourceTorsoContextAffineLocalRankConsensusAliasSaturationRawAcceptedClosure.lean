import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawAcceptedScopes

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch
open CoverEliminate.Order.Blocks (Together)

set_option maxHeartbeats 280000
set_option maxRecDepth 2000
attribute [local irreducible] learn Alias.find next mid close compact ProjectedPins.viable Tables.decide

private theorem live_group {b : Batch} (cert : Grouped b) {v : Nat}
    (live : v ∈ Closure.names b) : v ∈ liveNames := by
  rcases List.mem_append.mp live with base | reports
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp base
    obtain ⟨r,hr,used⟩ := List.mem_flatten.mp hl
    exact List.mem_append_right _ (cert.frame r hr l used)
  · obtain ⟨r,hr,use⟩ := List.mem_flatMap.mp reports
    exact (cert.scopes r hr).elim (fun sub => List.mem_append_left _ (sub use))
      (fun sub => List.mem_append_right _ (sub use))

private theorem grouped_quiet {b : Batch} (cert : Grouped b) : learn b = [] := by
  by_contra has
  obtain ⟨l,used⟩ := List.exists_mem_of_ne_nil _ has
  have checked : liveNames.all (fun v => [false,true].all (fun bit =>
      models.any (fun a => a.contains v == !bit))) = true := by decide +kernel
  obtain ⟨a,found,test⟩ := List.any_eq_true.mp
    (checked_bits (List.all_eq_true.mp checked l.1 (live_group cert (Closure.learned_names cert.ready used))) l.2)
  have conflict := (learns_only_fixed (cert.models a found) used).symm.trans (beq_iff_eq.mp test)
  cases h : l.2 <;> rw [h] at conflict <;> cases conflict

private theorem grouped_alias {b : Batch} {p : Link} (cert : Grouped b)
    (chosen : Alias.find b = some p) : p.1 ∈ hubNames ∧ p.2.1 ∈ hubNames := by
  obtain ⟨v,u⟩ := find_names chosen
  obtain ⟨ordered,law⟩ := find_sound cert.ready.1 chosen
  have liveV := live_group cert v
  have liveU := live_group cert u
  have test : liveNames.all (fun i => liveNames.all (fun j => [false,true].all (fun bit =>
      if j < i ∧ ¬ (i ∈ hubNames ∧ j ∈ hubNames) then models.any (fun a =>
        a.contains i != SignedPropagationSubstitution.signedValue (a.contains j) bit)
      else true))) = true := by decide +kernel
  by_contra split
  have found := checked_bits
    (List.all_eq_true.mp (List.all_eq_true.mp test p.1 liveV) p.2.1 liveU) p.2.2
  have opposite : models.any (fun a => a.contains p.1 !=
      SignedPropagationSubstitution.signedValue (a.contains p.2.1) p.2.2) = true := by
    simpa [ordered,split] using found
  obtain ⟨a,ha,opposes⟩ := List.any_eq_true.mp opposite
  have forced := law a.contains (cert.models a ha)
  unfold Holds at forced
  rw [forced] at opposes
  simp at opposes

private theorem rename_hub {p : Link} (targetHub : p.2.1 ∈ hubNames) {v : Nat} (prior : v ∈ hubNames) :
    (substitution p v).1 ∈ hubNames := by
  by_cases hit : v = p.1
  · simp [substitution,hit,targetHub]
  · simp [substitution,hit,prior]

private theorem rename_choice {p : Link} (sourceHub : p.1 ∈ hubNames) {r : Names}
    (prior : r ⊆ choiceNames) : r.map (fun v => (substitution p v).1) = r := by
  calc
    _ = r.map id := List.map_congr_left fun v hv => by
      have different : v ≠ p.1 := by
        intro same
        have checked := choice_disjoint (same ▸ prior hv)
        rw [grouping,List.contains_iff_mem.mpr sourceHub] at checked
        cases checked
      simp [substitution,different]
    _ = r := List.map_id _

private theorem grouped_step {b after : Batch} (cert : Grouped b) (stepped : next b = some after) :
    Grouped after := by
  have original := stepped
  rw [next_empty (grouped_quiet cert)] at stepped
  obtain ⟨p,chosen,rfl⟩ := Option.map_eq_some_iff.mp stepped
  obtain ⟨sourceHub,targetHub⟩ := grouped_alias cert chosen
  refine ⟨(next_spec cert.ready original).1,?_,?_,?_,
    fun a ha => next_preserves_model cert.ready original (cert.models a ha)⟩
  · intro row used lit inRow
    obtain ⟨old,hr,rfl⟩ := List.mem_map.mp (List.mem_filter.mp used).1
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp inRow
    exact rename_hub targetHub (cert.frame old hr l hl)
  · intro r used
    obtain ⟨old,prior,rfl⟩ := List.mem_map.mp used
    change old.1.map (fun v => (substitution p v).1) ⊆ choiceNames ∨
      old.1.map (fun v => (substitution p v).1) ⊆ hubNames
    rcases cert.scopes old prior with left | right
    · left
      rwa [rename_choice sourceHub left]
    · right
      intro v live
      obtain ⟨x,seen,rfl⟩ := List.mem_map.mp live
      exact rename_hub targetHub (right seen)
  · obtain ⟨r,hr,shape⟩ := cert.choice
    refine ⟨_,List.mem_map_of_mem hr,?_⟩
    change r.1.map (fun v => (substitution p v).1) = choiceNames
    rw [shape,rename_choice (r := choiceNames) sourceHub (fun _ h => h)]

theorem grouped_tick {s : State} (cert : Grouped s.2) : Grouped (tick s).2 := by
  rcases s with ⟨done,b⟩
  cases done
  · cases go : next b with
    | none => simpa [tick,go] using cert
    | some after => simpa [tick,go] using grouped_step cert go
  · exact cert

private theorem price_scopes {b : Batch} (cert : Grouped b)
    {row : Names} (used : row ∈ CoverEliminate.Scope.erase (prices b)) :
    row ⊆ choiceNames ∨ row ⊆ hubNames := by
  rw [erase_saved_prices] at used
  rcases List.mem_append.mp used with frame | reports
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp frame
    right
    intro x yes
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp yes)
    exact cert.frame r hr l hl
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp reports
    exact cert.scopes r hr

private theorem grouped_prices {b : Batch} (cert : Grouped b) :
    CoverEliminate.Order.Interface.Respects grouping groupNames (CoverEliminate.Scope.erase (prices b)) := by
  have left {v : Nat} (h : v ∈ choiceNames) : grouping v = false := choice_disjoint h
  have right {v : Nat} (h : v ∈ hubNames) : grouping v = true := List.contains_iff_mem.mpr h
  constructor
  · intro v used
    obtain ⟨row,hr,live⟩ := CoverEliminate.Scope.mem_names.mp used
    rcases price_scopes cert hr with c | h
    · rw [left (c live)]
      exact c live
    · rw [right (h live)]
      exact h live
  · rintro x y ⟨r,hr,hx,hy⟩
    rcases price_scopes cert hr with c | h
    · exact (left (c hx)).trans (left (c hy)).symm
    · exact (right (h hx)).trans (right (h hy)).symm

theorem grouped_accepts {terminal : Batch} (cert : Grouped terminal) :
    Tables.decide 1 2 terminal = some true := by
  obtain ⟨r,used,names⟩ := cert.choice
  have active : [0] ⊆ CoverEliminate.Scope.names (CoverEliminate.Scope.erase (prices terminal)) := by
    intro v hv
    obtain rfl := List.mem_singleton.mp hv
    refine CoverEliminate.Scope.mem_names.mpr ⟨r.1,?_,?_⟩
    · rw [erase_saved_prices]
      exact List.mem_append_right _ (List.mem_map_of_mem used)
    · rw [names]
      decide
  have existsOrder : (CoverEliminate.Order.Interface.schedule 1 2 (CoverEliminate.Scope.erase (prices terminal))).isSome = true :=
    CoverEliminate.Order.Interface.schedule_of_grouping (held := [0]) (grouped_prices cert)
      (fun side => by cases side <;> decide) (by decide) active (by decide)
  have someAnswer : (Tables.decide 1 2 terminal).isSome = true := by
    unfold Tables.decide
    cases endBinary : binaryFinish terminal with
    | none => rw [CoverEliminate.Order.Interface.solve_available]; exact existsOrder
    | some f => rfl
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp someAnswer
  have trueAnswer := (Tables.decide_exact cert.ready answer).mpr
    ⟨_,cert.models [0,5] (by decide)⟩
  exact answer.trans (congrArg some trueAnswer)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
