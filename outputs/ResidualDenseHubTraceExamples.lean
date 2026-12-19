import ResidualDenseHubTraceLower

namespace CanonicalResidual.DenseHub.TraceExamples

open Cslib.Logic.PL
open DenseCore (complete HasTwoRoots)

private def cube : CNF Nat := ThreePortEdges.phases.map (ThreePortEdges.pins (0,1,2))

private def trimmed : CNF Nat := cube.drop 1

private theorem cube_roots : HasTwoRoots cube :=
  ⟨0,by decide +kernel,1,by decide +kernel,by decide⟩

private theorem trimmed_roots : HasTwoRoots trimmed :=
  ⟨0,by decide +kernel,1,by decide +kernel,by decide⟩

theorem unsat_threshold :
    Probe.scan 2 ((complete cube).restrict 0 false) = true ∧
    Probe.scan 1 ((complete cube).restrict 0 true) = false ∧
    Probe.scan 2 ((complete cube).restrict 0 true) = true := by
  refine ⟨Probe.trace_scan 2 _ (hub_trace cube_roots),?_⟩
  rw [positive_scan_eq cube_roots 1,positive_scan_eq cube_roots 2]
  decide +kernel

theorem single_row_restores_model :
    Probe.scan 2 ((complete trimmed).restrict 0 false) = true ∧
    ((complete trimmed).restrict 0 true).Satisfiable ∧
    ∀ k, Probe.scan k ((complete trimmed).restrict 0 true) = false := by
  have phase := Probe.trace_scan 2 _ (hub_trace trimmed_roots)
  have model : trimmed.Satisfiable := ⟨fun _ => true,by decide +kernel⟩
  refine ⟨phase,(true_phase_sat phase).mpr ((DenseCore.complete_sat trimmed).mpr model),?_⟩
  intro k
  rw [positive_scan_eq trimmed_roots]
  exact Bool.eq_false_iff.mpr fun found => Probe.scan_sound found model

end CanonicalResidual.DenseHub.TraceExamples
