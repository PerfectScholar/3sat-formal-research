import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationUnanimous
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensusAliasSaturationMergeChecks

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation

open Cslib.Logic.PL
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

private def gateReport (released : Bool) : Report := (sample released).2[1]!
private def gateLink : Link := (4,3,false)
private def opposed : Literal Nat := (5,true)
private def unequalRow : Pins := [(3,false),(4,true),(5,false)]
private def equalRow : Pins := [(3,false),(4,false),(5,false)]

private theorem gate_used (released : Bool) : gateReport released ∈ (sample released).2 := by
  cases released <;> decide +kernel

private theorem transformed_gate (released : Bool) :
    transform (sample released).1 gateLink (gateReport released) = mergedGate released := by
  have h := congrArg (fun b : Batch => b.2[1]?) (first_merge released)
  change some (transform (sample released).1 gateLink (gateReport released)) =
    some (mergedGate released) at h
  exact Option.some.inj h

private theorem off_after_rename :
    opposed ∉ unequalRow.map (SignedPropagationSubstitution.rename (substitution gateLink)) ∧
      opposed ∉ equalRow.map (SignedPropagationSubstitution.rename (substitution gateLink)) := by
  decide +kernel

theorem gated_counterphase_removed :
    unequalRow ∈ (gateReport false).2.2 ∧
      ProjectedPins.viable (sample false).1 unequalRow = true ∧
      ProjectedPins.viable (restricted (sample false).1 gateLink) unequalRow = false := by
  have accepted : unequalRow ∈ (gateReport false).2.2 := by decide +kernel
  have original : ProjectedPins.viable (sample false).1 unequalRow = true := by
    refine (ProjectedPins.viable_exact (root_ready false).1 unequalRow).mpr
      ⟨([0,4] : Names).contains,by decide +kernel,?_⟩
    intro l hl
    have pins : unequalRow.all (fun q => ([0,4] : Names).contains q.1 == q.2) = true := by
      decide +kernel
    exact beq_iff_eq.mp (List.all_eq_true.mp pins l hl)
  have inside : opposed.1 ∈ (transform (sample false).1 gateLink (gateReport false)).1 := by
    rw [transformed_gate]
    decide +kernel
  have learned : opposed ∈ reportForced (merge (sample false) gateLink).1
      (transform (sample false).1 gateLink (gateReport false)) := by
    change opposed ∈ reportForced (merge (sample false) (4,3,false)).1
      (transform (sample false).1 gateLink (gateReport false))
    rw [first_merge,transformed_gate]
    refine unanimous_implies_learned (mid_ready false).1 (by decide +kernel) ?_
    intro s hs
    have checked : (mergedGate false).2.2.all (fun q => q.contains opposed) = true := by
      decide +kernel
    exact List.contains_iff_mem.mp (List.all_eq_true.mp checked s hs)
  exact ⟨accepted,original,learned_unit_blocks_counterphase
    (root_ready false) (gate_used false) (by decide +kernel) inside learned accepted off_after_rename.1⟩

theorem released_counterphase_kept :
    equalRow ∈ (gateReport true).2.2 ∧
      ProjectedPins.viable (restricted (sample true).1 gateLink) equalRow = true ∧
      opposed ∉ reportForced (merge (sample true) gateLink).1
        (transform (sample true).1 gateLink (gateReport true)) := by
  have accepted : equalRow ∈ (gateReport true).2.2 := by decide +kernel
  have survives : ProjectedPins.viable (restricted (sample true).1 gateLink) equalRow = true := by
    refine (ProjectedPins.viable_exact (restricted_binary (root_ready true).1 _) _).mpr
      ⟨([0] : Names).contains,?_,?_⟩
    · apply (restricted_exact _ _ _).mpr
      exact ⟨by decide +kernel,rfl⟩
    · intro l hl
      have pins : equalRow.all (fun q => ([0] : Names).contains q.1 == q.2) = true := by
        decide +kernel
      exact beq_iff_eq.mp (List.all_eq_true.mp pins l hl)
  have inside : opposed.1 ∈ (transform (sample true).1 gateLink (gateReport true)).1 := by
    rw [transformed_gate]
    decide +kernel
  refine ⟨accepted,survives,?_⟩
  intro learned
  exact off_after_rename.2 ((wakes_exactly_when_no_counterphase_survives
    (root_ready true) (gate_used true) (by decide +kernel) ⟨equalRow,accepted,survives⟩ inside).mp
    learned equalRow accepted survives)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus.Alias.Saturation
