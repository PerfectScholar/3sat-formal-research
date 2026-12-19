import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextAffineNative
import ResidualProbeSharedSeedPairCoverSignedInteractionSourceTorsoContextHornControls

namespace CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine

open Cslib.Logic.PL Cslib.Complexity
open SourceBackdoor (Names)
open CanonicalResidual.ProjectionWidth.RelativeBorder.PortChain.Sparse.Edge.Branch

set_option maxRecDepth 24000
set_option maxHeartbeats 6500000

private def fixtureCore : CNF Nat := [[(0,true),(1,true),(2,true)]]

private def openBase : CNF Nat := binaryRows (Horn.fixture true)

theorem affine_exactly_on_old_horn_miss :
    (compile (Horn.fixture false)).isSome = true ∧ compile (Horn.fixture true) = none := by
  decide +kernel

theorem open_case_no_affine_lift :
    ∃ table, read (budget openBase fixtureCore) openBase fixtureCore [0,1,2] = some table ∧
      ¬ ∃ system : XORSAT.System, Represents [0,1,2] table.1 table.2 system := by
  have tableAvailable : (read (budget openBase fixtureCore) openBase fixtureCore [0,1,2]).isSome = true := by
    decide +kernel
  obtain ⟨table,listed⟩ := Option.isSome_iff_exists.mp tableAvailable
  refine ⟨table,listed,?_⟩
  have thin : ProjectedPins.Binary openBase := fun _ hr => (mem_binary.mp hr).2
  have missing : inspect openBase fixtureCore [0,1,2] = none := by decide +kernel
  intro alternative
  have yes := (inspect_iff_affine listed thin).mpr alternative
  simp [missing] at yes

theorem xor_of_admitted_points_is_rejected :
    ∃ table, read (budget openBase fixtureCore) openBase fixtureCore [0,1,2] = some table ∧
      stamp [0,1,2] (fun v => v == 2) ∈ table.2 ∧
      stamp [0,1,2] (fun v => v == 0) ∈ table.2 ∧
      stamp [0,1,2] (fun v => v == 0 || v == 2) ∈ table.2 ∧
      stamp [0,1,2] (ScopeAffineSamples.xorTriple (fun v => v == 2) (fun v => v == 0)
        (fun v => v == 0 || v == 2)) ∈ table.1 ∧
      stamp [0,1,2] (ScopeAffineSamples.xorTriple (fun v => v == 2) (fun v => v == 0)
        (fun v => v == 0 || v == 2)) ∉ table.2 := by
  let result := read (budget openBase fixtureCore) openBase fixtureCore [0,1,2]
  let table := result.getD ([],[])
  exact ⟨table,by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel⟩

private def compiledCase : CanonicalResidual.AffineAbsorption.State :=
  (compile (Horn.fixture false)).getD ([],[])

private theorem compiled_case : compile (Horn.fixture false) = some compiledCase := by decide +kernel

theorem projected_case_is_odd_parity :
    (AffineRelativeBasis.project compiledCase).1 = [⟨[0,2,4],true⟩] := by decide +kernel

private theorem binary_case : ∀ r ∈ compiledCase.2, r.length ≤ 2 := by
  have shape := (compile_spec compiled_case).2.2
  intro r hr
  rw [shape] at hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  simpa [Clause.relabel] using (mem_binary.mp hq).2

theorem formerly_unoriented_case_decided : attempt 1 (Horn.fixture false) = some true := by
  have ready := (AffineRelativeBasis.solveRank_domain 1 compiledCase).mpr
    ⟨binary_case,Or.inr ⟨(AffineRelativeBasis.project compiledCase).1,
      by rw [projected_case_is_odd_parity]; rfl,fun _ _ => Iff.rfl⟩⟩
  obtain ⟨b,answer⟩ := Option.isSome_iff_exists.mp ready
  have found : attempt 1 (Horn.fixture false) = some b := by simp [attempt,compiled_case,answer]
  exact found.trans (congrArg some ((attempt_exact found).mpr (Horn.both_cases_sat false)))

theorem zero_rank_misses_this_case : attempt 0 (Horn.fixture false) = none := by
  cases reply : attempt 0 (Horn.fixture false) with
  | none => rfl
  | some answer =>
    have found : AffineRelativeBasis.solveRank 0 compiledCase = some answer := by
      simpa [attempt,compiled_case] using reply
    have ready := (AffineRelativeBasis.solveRank_domain 0 compiledCase).mp (by simp [found])
    let base := AffineFrameConsequences.hull compiledCase.2
    rcases ready.2 with no | ⟨chosen,fit,presents⟩
    · obtain ⟨w,hw,hb⟩ := (AffineRelativeBasis.project_sat compiledCase).mpr
        ((compile_exact compiled_case).mpr (Horn.both_cases_sat false))
      exact (no ⟨w,(AffineRelativeBasis.holds_append _ _ _).mpr
        ⟨hw,AffineFrameConsequences.hull_holds binary_case hb⟩⟩).elim
    · have empty : chosen = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp fit)
      subst chosen
      have zeroModel : compiledCase.2.eval (fun _ => false) = true := by decide +kernel
      have recorded : base.Holds (fun _ => false) := AffineFrameConsequences.hull_holds binary_case zeroModel
      have impossible := (presents (fun _ => false) recorded).mp (fun _ h => False.elim (List.not_mem_nil h))
      rw [projected_case_is_odd_parity] at impossible
      exact (Bool.false_ne_true (impossible _ List.mem_cons_self)).elim

end CanonicalResidual.Probe.SharedSeedConsequences.Search.PairCover.SignedInteraction.SourceTorso.Context.Affine
