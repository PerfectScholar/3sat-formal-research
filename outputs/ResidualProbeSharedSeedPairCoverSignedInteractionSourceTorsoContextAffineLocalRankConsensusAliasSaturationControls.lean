import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationSignatures
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationWidthCertificates

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 750000
attribute [local irreducible] learn Alias.find Tables.decide close

theorem close_of_none {b : Batch} (closed : next b = none) : close b = b := by
  unfold close
  have frozen (n : Nat) : tick^[n+1] (false,b) = (true,b) := by
    induction n with
    | zero => simp [tick,closed]
    | succ n ih => rw [Function.iterate_succ_apply',ih]; rfl
  rw [frozen]

private theorem compact_of_quiet {b : Batch} (quiet : learn b = []) : compact b = b := by
  simp [compact,quiet,FloodClosure.collision]

private theorem unary_closure_of_quiet {b : Batch} (quiet : learn b = []) :
    Closure.close b = b := by
  have known : learn (compact b) = [] := (compact_of_quiet quiet).symm ▸ quiet
  exact (Closure.close_of_one_more (batch := b) known).trans (compact_of_quiet quiet)

theorem replay_at_alias {held width : Nat} {b : Batch} {p : Link} (quiet : learn b = [])
    (chosen : Alias.find b = some p) (before : Tables.decide held width b = none)
    (middle : Tables.decide held width (merge b p) = none) :
    Alias.decide held width b = none ∧
      decide held width b = Tables.decide held width (close (merge b p)) := by
  have reduced := compact_of_quiet quiet
  have closed := unary_closure_of_quiet quiet
  constructor
  · simp only [Alias.decide,before,Option.orElse_none,reduced,Alias.afterFirst,closed,
      Alias.atClosure,Alias.withAlias,chosen,Option.bind_some,middle]
  · simp only [decide,before,Option.orElse_none,reduced,afterFirst,closed,atClosure,withAliases,
      chosen,Option.bind_some,afterMerge,middle]

theorem alternating_rescues_width_two :
    Alias.decide 1 2 (sample false) = none ∧ decide 1 2 (sample false) = some true := by
  have before := root_declines false
  have middle : Tables.decide 1 2 (merge (sample false) (4,3,false)) = none := by
    rw [first_merge]
    exact mid_declines false
  obtain ⟨old,new⟩ := replay_at_alias (quiet_at_start false) (first_found false) before middle
  have finished : close (merged false) = resolved :=
    close_of_one (b := merged false) (a := resolved) control_two_steps.2.2.2 stop_resolved
  refine ⟨old,?_⟩
  rw [new,first_merge,finished,final_accepts]

theorem one_released_phase_blocks_width_two :
    close (sample true) = merged true ∧
      decide 1 2 (sample true) = none ∧ (∃ a, Model (sample true) a) := by
  have first : next (sample true) = some (merged true) := by
    simp only [next_empty (quiet_at_start true),first_found,Option.map_some,first_merge]
  have middle : Tables.decide 1 2 (merge (sample true) (4,3,false)) = none := by
    rw [first_merge]
    exact mid_declines true
  have new := (replay_at_alias (quiet_at_start true) (first_found true) (root_declines true) middle).2
  refine ⟨close_of_one first stop_released,?_,?_⟩
  · rw [new,first_merge,close_of_none stop_released,mid_declines]
  · exact ⟨([0] : Names).contains,model_of_check (by decide +kernel)⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

