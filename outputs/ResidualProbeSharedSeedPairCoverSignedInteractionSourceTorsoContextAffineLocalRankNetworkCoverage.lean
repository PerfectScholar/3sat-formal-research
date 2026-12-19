import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankNetwork
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1050000

theorem observe_complete {k cap w : Nat} {base : CNF Nat} {s : Mixed} {ports : Names}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary s.2)
    (fits : s.1.length ≤ k) (size : ports.length ≤ w) (budget : 2^w ≤ cap) :
    ∃ r, observe k cap base s ports = some r := by
  let phases := ProjectedPins.projection base ports
  let seen := replies k (prepare s ports) phases
  have count : phases.length ≤ cap := (ProjectedPins.projection_length_le base ports).trans
    ((Nat.pow_le_pow_right (by decide) size).trans budget)
  have listed := ProjectedPins.run_complete thin count
  have checked : seen.all (fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro report hr
    obtain ⟨pins,_,rfl⟩ := List.mem_map.mp hr
    exact phase_total localThin fits pins
  exact ⟨(ports,phases,positives seen),by simp only [observe,show
    ProjectedPins.run (base,cap) ports = some phases from listed,Option.bind_some,show
    (replies k (prepare s ports) phases).all (fun r => r.2.isSome) = true from checked,ite_true]; rfl⟩

theorem collect_complete {k cap w : Nat} {s : Mixed} (thin : ProjectedPins.Binary s.2) (budget : 2^w ≤ cap)
    (fits : ∀ b ∈ (layout s).1, (piece s b).1.length ≤ k)
    (sizes : ∀ b ∈ (layout s).1, (boundary (layout s).2.distinctVars b).length ≤ w) :
    ∃ batch, collect k cap s = some batch := by
  have narrow : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  by_cases live : XORSAT.solve s.1 = true
  · let out := layout s
    let rs := gather k cap s out
    have all : rs.all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro x hx
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
      obtain ⟨r,wrote⟩ := observe_complete (cross_width thin) (piece_width thin b)
        (fits b hb) (sizes b hb) budget
      exact Option.isSome_iff_exists.mpr ⟨r,wrote⟩
    exact ⟨(out.2,rs.filterMap id),by simp only [collect,narrow,live,ite_true,finish,show
      (gather k cap s (layout s)).all Option.isSome = true from all]; rfl⟩
  · exact ⟨([[]],[]),by simp [collect,narrow,live]⟩

theorem penalty_count (r : Report) : (penalty r).2.length ≤ r.2.1.length := by
  simp only [penalty,List.length_map,negative]
  exact List.length_filter_le _ _

theorem clause_table_count {r : Clause Nat} (short : r.length ≤ 2) : (clauseTable r).2.length ≤ 4 := by
  have scope : (clauseScope r).length ≤ 2 :=
    (List.dedup_sublist _).length_le.trans (by simpa only [List.length_map] using short)
  simp only [clauseTable,CoverEliminate.tableOf,List.length_map,Pendant.alternatives_complete scope,
    List.length_sublists']
  exact Nat.pow_le_pow_right (by decide) scope

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank.Tables
