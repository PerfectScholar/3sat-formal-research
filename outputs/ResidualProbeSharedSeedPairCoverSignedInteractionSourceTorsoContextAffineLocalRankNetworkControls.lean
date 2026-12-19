import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetwork
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetworkCoverage
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity
open PhaseJoin.AffineClauseVolume (Satisfiable)

set_option maxRecDepth 23000
set_option maxHeartbeats 8500000

private def word (a b c : Bool) : Pins := [(0,a),(1,b),(2,c)]

private def exactlyOne : Report :=
  ([0,1,2],
    [word false false false,word false false true,word false true false,word false true true,
      word true false false,word true false true,word true true false,word true true true],
    [word false false true,word false true false,word true false false])

private def star (hub : Nat) : CNF Nat := [[(0,true),(hub,true)],[(1,true),(hub,true)],[(2,true),(hub,true)]]

private def hubWire (useEdge : Bool) : CNF Nat := if useEdge then [[(3,true),(4,true)]] else []

private def forks (useEdge : Bool) : Mixed :=
  (opened.1,opened.2 ++ star 4 ++ hubWire useEdge)

private def singleBatch : Batch := (star 3,[exactlyOne])

private def forkBatch (useEdge : Bool) : Batch := (star 3 ++ star 4 ++ hubWire useEdge,[exactlyOne])

private theorem opened_tables : collect 1 8 opened = some singleBatch := by
  apply beq_iff_eq.mp
  decide +kernel

private theorem fork_tables (useEdge : Bool) : collect 1 8 (forks useEdge) = some (forkBatch useEdge) := by
  cases useEdge <;> apply beq_iff_eq.mp <;> decide +kernel

theorem adding_hub_edge_keeps_reports :
    (collect 1 8 (forks false)).map Prod.snd = (collect 1 8 (forks true)).map Prod.snd := by
  rw [fork_tables,fork_tables]
  rfl

private theorem fork_satisfiable (useEdge : Bool) : Satisfiable (forks useEdge) := by
  let a (v : Nat) : Bool := v == 2 || v == 3 || v == 4
  refine ⟨a,?_,by cases useEdge <;> decide +kernel⟩
  intro e he
  have e0 : e = (⟨[0,1,2],true⟩ : AffineEquation Nat) := by
    change e ∈ ([⟨[0,1,2],true⟩] : XORSAT.System) at he
    exact List.mem_singleton.mp he
  subst e
  decide +kernel

private theorem success_of_schedule {s : Mixed} {batch : Batch} (h : collect 1 8 s = some batch)
    (possible : (CoverEliminate.Order.Interface.schedule 1 3 (CoverEliminate.Scope.erase (prices batch))).isSome = true)
    (sat : Satisfiable s) : attempt 1 8 1 3 s = some true := by
  have ok : (decide 1 3 batch).isSome = true := by
    cases b : binaryFinish batch with
    | some g => simp [decide,b]
    | none =>
      simpa only [decide,b,CoverEliminate.Order.Interface.solve_available] using possible
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp ok
  have got : attempt 1 8 1 3 s = some b := by simp [attempt,h,answer]
  exact got.trans (congrArg some ((attempt_exact got).mpr sat))

theorem opened_three_ports_decided : attempt 1 8 1 3 opened = some true :=
  success_of_schedule opened_tables (by decide +kernel) opening_third_port_declines_despite_satisfiability.2.2

theorem fork_one_edge_controls_width :
    attempt 1 8 1 3 (forks false) = some true ∧
    attempt 1 8 1 3 (forks true) = none ∧ Satisfiable (forks true) := by
  refine ⟨success_of_schedule (fork_tables false) (by decide +kernel) (fork_satisfiable false),
    ?_,fork_satisfiable true⟩
  have nonbinary : binaryFinish (forkBatch true) = none := by decide +kernel
  have notScheduled : CoverEliminate.Order.Interface.schedule 1 3
      (CoverEliminate.Scope.erase (prices (forkBatch true))) = none := by decide +kernel
  simp [attempt,fork_tables,decide,nonbinary,CoverEliminate.Order.Interface.solve,notScheduled]

theorem every_linked_first_pivot_requires_four {v : Nat}
    (live : v ∈ CoverEliminate.names (prices (forkBatch true))) :
    (CoverEliminate.boundary (prices (forkBatch true)) v).length = 4 := by
  let net := prices (forkBatch true)
  have checked : (CoverEliminate.names net).all (fun v =>
      Decidable.decide ((CoverEliminate.boundary net v).length = 4)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked v live)

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
