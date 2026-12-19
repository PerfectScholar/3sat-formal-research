import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRank
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextKeys

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1200000

theorem prepare_shape {s : Mixed} {ports : Names} {saved : Mixed} (found : prepare s ports = some saved) :
    saved.2 = s.2 ∧ saved.1.length ≤ s.1.length := by
  simp only [prepare] at found
  split at found
  · obtain rfl := Option.some.inj found
    exact ⟨rfl,(AffineRelativeBasis.select_length _ _).trans (PhaseJoin.AffineRows.project_length _ _)⟩
  · contradiction

theorem phase_total {k : Nat} {s : Mixed} {p : Names} (thin : ProjectedPins.Binary s.2)
    (fits : s.1.length ≤ k) (pins : Pins) : (phase k (prepare s p) pins).isSome = true := by
  cases saved : prepare s p with
  | none => simp [phase]
  | some plan =>
    obtain ⟨same,cap⟩ := prepare_shape saved
    rw [phase,Option.elim_some,AffineRelativeBasis.solveBudget_domain]
    refine ⟨cap.trans fits,?_⟩
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact thin r (same ▸ old)
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp new
      simp

theorem inspect_of_binary_keys {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports keys : Names}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary s.2)
    (fits : s.1.length ≤ k) (enough : 4 ≤ cap) (inside : keys ⊆ ports) (small : keys.length ≤ 2)
    (determines : Context.Determines base ports keys) :
    ∃ g, inspect k cap base s ports = some g := by
  let phases := ProjectedPins.projection base ports
  let answers := replies k (prepare s ports) phases
  have count : phases.length ≤ cap := (Context.projection_keys_count thin determines).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) small).trans enough)
  have listed : ProjectedPins.run (base,cap) ports = some phases := ProjectedPins.run_complete thin count
  have tested : answers.all (fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    obtain ⟨pins,_,rfl⟩ := List.mem_map.mp hp
    exact phase_total localThin fits pins
  have summarized := Context.binary_keys_summarize thin inside small determines
    (positives_subset k (prepare s ports) phases)
  obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp summarized
  change Context.summarize ports phases (positives answers) = some g at found
  exact ⟨g,by simp only [inspect,listed,Option.bind_some,finishPacket,show
      (replies k (prepare s ports) phases).all (fun r => r.2.isSome) = true from tested,ite_true,show
      Context.summarize ports phases (positives (replies k (prepare s ports) phases)) = some g from found]⟩

theorem compile_of_two_ports {k cap : Nat} {s : Mixed} (thin : ProjectedPins.Binary s.2) (enough : 4 ≤ cap)
    (localRank : ∀ b ∈ (layout s).1, (piece s b).1.length ≤ k)
    (portBound : ∀ b ∈ (layout s).1, (boundary (layout s).2.distinctVars b).length ≤ 2) :
    ∃ g, compile k cap s = some g := by
  have narrow : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  by_cases live : XORSAT.solve s.1 = true
  · have all : (build k cap s (layout s)).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      have bound := portBound b hb
      obtain ⟨g,found⟩ := inspect_of_binary_keys (cross_width thin) (piece_width thin b)
        (localRank b hb) enough (List.Subset.refl _) bound (fun _ _ _ _ agrees => agrees)
      change (inspect k cap (layout s).2 (piece s b) (boundary (layout s).2.distinctVars b)).isSome = true
      simp [found]
    exact ⟨assemble (layout s).2 (build k cap s (layout s)),
      by simp only [compile,narrow,live,ite_true,Context.finish,all]⟩
  · exact ⟨[[]],by simp [compile,narrow,live]⟩

theorem attempt_of_two_ports {k cap : Nat} {s : Mixed} (thin : ProjectedPins.Binary s.2) (enough : 4 ≤ cap)
    (localRank : ∀ b ∈ (layout s).1, (piece s b).1.length ≤ k)
    (portBound : ∀ b ∈ (layout s).1, (boundary (layout s).2.distinctVars b).length ≤ 2) :
    ∃ answer, attempt k cap s = some answer := by
  obtain ⟨g,selected⟩ := compile_of_two_ports thin enough localRank portBound
  exact ⟨TwoSAT.solve g,by simp [attempt,selected]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
