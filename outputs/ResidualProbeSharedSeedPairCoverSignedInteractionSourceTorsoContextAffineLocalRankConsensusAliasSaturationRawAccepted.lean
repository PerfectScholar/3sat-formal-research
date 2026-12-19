import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationRawAcceptedClosure

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.SemanticSupport
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 300000
attribute [local irreducible] learn Alias.find next ProjectedPins.viable Tables.decide compact Closure.close Saturation.decide
  close merge mid SourceControl.concrete

private theorem grouped_after_move {b after : Batch}
    (step : next b = some after) (cert : Grouped after) : Grouped (close b) := by
  have remaining (n : Nat) : Grouped (tick^[n] (false,after)).2 := by
    induction n with
    | zero => exact cert
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact grouped_tick ih
  have first : tick (false,b) = (false,after) := by
    simp only [tick,Bool.false_eq_true,ite_false,step]
  unfold close
  rw [Function.iterate_succ_apply,first]
  exact remaining _

theorem terminal_accepts : Tables.decide 1 2 (close (mid false)) = some true :=
  grouped_accepts (terminal := close (mid false))
    (grouped_after_move (b := mid false) (after := compact (mid false)) raw_second_move after_unit)

theorem accepts_after_alias {b : Batch} {p : Link} {held width : Nat}
    (ready : Ready b) (model : ∃ a, Model b a) (quiet : learn b = [])
    (found : Alias.find b = some p)
    (finished : Tables.decide held width (close (merge b p)) = some true) :
    Saturation.decide held width b = some true := by
  have still : compact b = b := by simp [compact,quiet,FloodClosure.collision]
  have settled : Closure.close b = b :=
    (Closure.close_of_one_more (batch := b) (still.symm ▸ quiet)).trans still
  cases before : Tables.decide held width b with
  | some verdict =>
    have yes := (Tables.decide_exact ready before).mpr model
    simp [Saturation.decide,before,yes]
  | none =>
    have continued : Saturation.decide held width b = afterMerge held width (merge b p) := by
      simp only [Saturation.decide,before,Option.orElse_none,still,afterFirst,settled,
        atClosure,withAliases,found,Option.bind_some]
    rw [continued]
    cases middle : Tables.decide held width (merge b p) with
    | some verdict =>
      have stepped : next b = some (merge b p) := by simp [next_empty quiet,found]
      have facts := next_spec ready stepped
      have yes := (Tables.decide_exact facts.1 middle).mpr (facts.2.1.mpr model)
      simp [afterMerge,middle,yes]
    | none => simpa only [afterMerge,middle,Option.orElse_none] using finished

theorem gated_raw_width_two_accepts : attempt 2 8 1 2 (formula false) = some true := by
  let root := SourceControl.concrete false
  have model : ∃ a, Model root a := ⟨([0,5] : Names).contains,root_model (a := [0,5]) (by decide)⟩
  have found : Alias.find root = some SourceControl.gateLink := raw_alias_found (raw_concrete_collected false)
  have final : Tables.decide 1 2 (close (merge root SourceControl.gateLink)) = some true := by
    simpa only [mid,root] using terminal_accepts
  have proved :=
    accepts_after_alias (b := root) (p := SourceControl.gateLink) (held := 1) (width := 2)
      concrete_ready model (source_quiet false) found final
  rw [attempt,Saturation.attempt,raw_concrete_collected false,Option.bind_some]
  exact proved

theorem gated_raw_solver_accepts : solveCNF 2 8 1 2 (formula false) = some true := by
  rw [solveCNF,gated_raw_width_two_accepts,Option.orElse_some]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation.Raw
