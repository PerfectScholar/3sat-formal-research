import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankConsensus
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus

open Cslib.Logic.PL
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

private def word (a b c : Bool) : Pins := [(0,a),(1,b),(2,c)]

private def report : Report :=
  ([0,1,2],
    [word false false false,word false false true,word false true false,word false true true,
      word true false false,word true false true,word true true false,word true true true],
    [word false false true,word false true false,word true false false])

private def star (hub : Nat) (a b : Bool) : CNF Nat :=
  [[(0,a),(hub,true)],[(1,b),(hub,true)],[(2,true),(hub,true)]]

private def wire : CNF Nat := [[(3,true),(4,true)]]

private def sample (a b : Bool) : Batch := (star 3 a b ++ star 4 true true ++ wire,[report])

private def linked : Mixed := (opened.1,opened.2 ++ star 4 true true ++ wire)

private theorem linked_report : collect 1 8 linked = some (sample true true) := by
  apply beq_iff_eq.mp
  decide +kernel

set_option maxRecDepth 50000 in
theorem linked_exterior_pins :
    ((learn (sample true true)).contains (3,true) &&
      (learn (sample true true)).contains (4,true)) = true := by decide +kernel

set_option maxRecDepth 50000 in
private theorem reduced_schedule (held width : Nat) {batch : Batch}
    (ready : Ready batch) (sat : ∃ a, Model batch a)
    (ok : (CoverEliminate.Order.Interface.schedule held width
      (CoverEliminate.Scope.erase (prices (compact batch)))).isSome = true) :
    Tables.decide held width (compact batch) = some true := by
  have available : (Tables.decide held width (compact batch)).isSome = true := by
    cases found : binaryFinish (compact batch) with
    | some g => simp [Tables.decide,found]
    | none => simpa only [Tables.decide,found,CoverEliminate.Order.Interface.solve_available] using ok
  obtain ⟨b,got⟩ := Option.isSome_iff_exists.mp available
  obtain ⟨next,law⟩ := compact_spec ready
  exact got.trans (congrArg some ((Tables.decide_exact next got).mpr (law.mpr sat)))

set_option maxRecDepth 50000 in
theorem linked_width_two_after_consensus :
    Tables.attempt 1 8 1 3 linked = none ∧ attempt 1 8 1 2 linked = some true := by
  refine ⟨fork_one_edge_controls_width.2.1,?_⟩
  have sat : Satisfiable linked := fork_one_edge_controls_width.2.2
  have ⟨ready,law⟩ := collect_spec linked_report
  have reduced : Tables.decide 1 2 (compact (sample true true)) = some true :=
    reduced_schedule 1 2 ready (law.mpr sat) (by decide +kernel)
  have h : decide 1 2 (sample true true) = some true := by
    cases old : Tables.decide 1 2 (sample true true) with
    | none => simp [decide,old,reduced]
    | some b =>
      have eq := (Tables.decide_exact ready old).mpr (law.mpr sat)
      simp [decide,old,eq]
  simp [attempt,linked_report,h]

private theorem sample_sat (b : Bool) : ∃ a, Model (sample false b) a := by
  let a (v : Nat) : Bool := v == 2 || v == 3 || v == 4
  refine ⟨a,?_,?_⟩
  · cases b <;> decide +kernel
  · intro r hr
    have eq : r = report := List.mem_singleton.mp hr
    subst r
    decide +kernel

set_option maxRecDepth 50000 in
theorem second_sign_releases_first_hub :
    ((learn (sample false true)).contains (3,true) &&
      !(learn (sample false false)).contains (3,true) &&
      (learn (sample false false)).contains (4,true)) = true := by decide +kernel

set_option maxRecDepth 50000 in
theorem released_hub_still_blocks_width_two :
    Tables.decide 1 2 (compact (sample false false)) = none ∧
      (∃ a, Model (sample false false) a) := by
  refine ⟨?_,sample_sat false⟩
  have nonbinary : binaryFinish (compact (sample false false)) = none := by decide +kernel
  have notScheduled : CoverEliminate.Order.Interface.schedule 1 2
      (CoverEliminate.Scope.erase (prices (compact (sample false false)))) = none := by decide +kernel
  simp [Tables.decide,nonbinary,CoverEliminate.Order.Interface.solve,notScheduled]

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables.Consensus

