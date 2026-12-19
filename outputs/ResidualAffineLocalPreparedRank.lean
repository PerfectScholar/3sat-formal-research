import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineLocalRankCoverage

/-! The local budget is on the prepared relative basis, including when incidences carry tautologies. -/
namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxHeartbeats 1350000

def BasisFits (k : Nat) (s : Mixed) (ports : Names) : Prop :=
  ∀ saved, prepare s ports = some saved → saved.1.length ≤ k

theorem phase_total_of_basis {k : Nat} {s : Mixed} {p : Names} (thin : ProjectedPins.Binary s.2)
    (fits : BasisFits k s p) (pins : Pins) :
    (phase k (prepare s p) pins).isSome = true := by
  cases ready : prepare s p with
  | none => simp [phase]
  | some saved =>
    have same := (prepare_shape ready).1
    rw [phase,Option.elim_some,AffineRelativeBasis.solveBudget_domain]
    refine ⟨fits saved ready,?_⟩
    intro r used
    rcases List.mem_append.mp used with old | new
    · exact thin r (same ▸ old)
    · obtain ⟨l,_,rfl⟩ := List.mem_map.mp new
      simp

theorem inspect_of_basis_two_ports {k cap : Nat} {base : CNF Nat} {s : Mixed} {ports : Names}
    (thin : ProjectedPins.Binary base) (localThin : ProjectedPins.Binary s.2)
    (fits : BasisFits k s ports) (enough : 4 ≤ cap) (small : ports.length ≤ 2) :
    ∃ g, inspect k cap base s ports = some g := by
  let phases := ProjectedPins.projection base ports
  let answers := replies k (prepare s ports) phases
  have determines : Context.Determines base ports ports := fun _ _ _ _ agrees => agrees
  have count : phases.length ≤ cap := (Context.projection_keys_count thin determines).trans
    ((Nat.pow_le_pow_right (by decide : 0 < 2) small).trans enough)
  have listed : ProjectedPins.run (base,cap) ports = some phases := ProjectedPins.run_complete thin count
  have tested : answers.all (fun r => r.2.isSome) = true := by
    apply List.all_eq_true.mpr
    intro q used
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
    exact phase_total_of_basis localThin fits p
  have summarized := Context.binary_keys_summarize thin (List.Subset.refl ports) small determines
    (positives_subset k (prepare s ports) phases)
  obtain ⟨g,found⟩ := Option.isSome_iff_exists.mp summarized
  refine ⟨g,?_⟩
  rw [inspect,listed,Option.bind_some,finishPacket]
  change (if answers.all (fun r => r.2.isSome) then summarize ports phases (positives answers) else none) = some g
  exact (ite_eq_left tested).trans found

theorem attempt_of_prepared_two_ports {k cap : Nat} {s : Mixed} (thin : ProjectedPins.Binary s.2)
    (enough : 4 ≤ cap)
    (ready : ∀ b ∈ (layout s).1,
      let ports := boundary (layout s).2.distinctVars b
      ports.length ≤ 2 ∧ BasisFits k (piece s b) ports) :
    ∃ answer, attempt k cap s = some answer := by
  have narrow : s.2.all AffineBinaryAbsorption.binary = true :=
    List.all_eq_true.mpr fun r hr => decide_eq_true (thin r hr)
  suffices found : ∃ g, compile k cap s = some g by
    obtain ⟨g,result⟩ := found
    exact ⟨TwoSAT.solve g,by simp [attempt,result]⟩
  by_cases live : XORSAT.solve s.1 = true
  · have all : (build k cap s (layout s)).all Option.isSome = true := by
      apply List.all_eq_true.mpr
      intro q hq
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hq
      obtain ⟨small,fits⟩ := ready b hb
      obtain ⟨g,found⟩ := inspect_of_basis_two_ports (cross_width thin) (piece_width thin b) fits enough small
      change (inspect k cap (layout s).2 (piece s b) (boundary (layout s).2.distinctVars b)).isSome = true
      simp [found]
    exact ⟨assemble (layout s).2 (build k cap s (layout s)),
      by simp only [compile,narrow,live,ite_true,Context.finish,all]⟩
  · exact ⟨[[]],by simp [compile,narrow,live]⟩

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine.LocalRank
