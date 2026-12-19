import ResidualTwoTerminalSignedPrune
import ResidualTwoTerminalSignedNative

/-! The exact off-diagonal source decision survives the blind bulk projection. -/
namespace CanonicalResidual.TwoTerminal.SignedExtension

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime TransparentSingleton

def compiledPhase (f : CNF Nat) : CNF Nat :=
  specification (compile f) ports (interior (compile f)) false true

def residual : CNF Nat → CNF Nat := prune ∘ compiledPhase

theorem compiledPhase_rows (f : CNF Nat) : compiledPhase f = phaseRows (PhaseHardness.compile f) false true :=
  specification_protect (base_nonempty f) (PhaseHardness.compile_width f) false true

private theorem compiledPhase_poly : ComputableInPolyTime compiledPhase encCNF encCNF := by
  change ComputableInPolyTime (fun f => specification (compile f) PhaseHardness.ports
    (PhaseHardness.interior (compile f)) false true) encCNF encCNF
  exact PhaseHardness.onePhaseFormula_poly.comp' compile_poly

theorem residual_poly : ComputableInPolyTime residual encCNF encCNF :=
  prune_poly.comp compiledPhase_poly

theorem residual_rows (f : CNF Nat) : residual f =
    outsideRows (withoutSpokes (PhaseHardness.compile f) false true) (removedNames (compiledPhase f)) := by
  simp only [residual,Function.comp_apply]
  rw [compiledPhase_rows,prune_phase_eq]

theorem residual_eval (f : CNF Nat) (σ : Nat → Bool) :
    (residual f).eval σ = true ↔ (PhaseHardness.compile f).eval (σ ∘ sourceName) = true ∧
      σ (sourceName 0) = false ∧ σ (sourceName 1) = true := by
  simp only [residual,Function.comp_apply]
  rw [compiledPhase_rows,prune_phase_eval,withoutSpokes_eval]

theorem residual_row_count (f : CNF Nat) :
    (residual f).length + 4 * (roots (PhaseHardness.compile f)).length ≤ (compiledPhase f).length := by
  simp only [residual,Function.comp_apply]
  rw [compiledPhase_rows]
  exact prune_phase_removed_count _ _ _

private theorem compiledPhase_sat (f : CNF Nat) : (compiledPhase f).Satisfiable ↔ f.Satisfiable := by
  have distinct : ports.1 ≠ ports.2 := by decide
  unfold compiledPhase
  rw [specification_with_ports (q := (ports,interior (compile f))) (f := compile f) distinct false true]
  change PhasePossible (compile f) ports (interior (compile f)) false true ↔ f.Satisfiable
  rw [phase_on_compiled]
  simp

theorem residual_sat (f : CNF Nat) : (residual f).Satisfiable ↔ f.Satisfiable := by
  rw [residual,Function.comp_apply,prune_sat,compiledPhase_sat]

theorem reduceSAT_to_prunedSAT : PolyTimeReducible encCNF encCNF SAT SAT :=
  ⟨residual,residual_poly,fun f => (residual_sat f).symm⟩

theorem P_eq_NP_if_residual_decider (d : CNF Nat → Bool)
    (poly : ComputableInPolyTime d encCNF encBool)
    (correct : ∀ f, d (residual f) = true ↔ (residual f).Satisfiable)
    {I : Type} (enc : I ↪ List Bool) : P enc = NP enc :=
  CookLevin.SAT_npComplete.P_eq_NP_of_mem_P
    (mem_P.mpr ⟨d ∘ residual,poly.comp residual_poly,
      fun f => ((correct f).trans (residual_sat f)).symm⟩) enc

end CanonicalResidual.TwoTerminal.SignedExtension

#print axioms CanonicalResidual.TwoTerminal.SignedExtension.residual_rows
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.residual_eval
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.residual_row_count
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.reduceSAT_to_prunedSAT
#print axioms CanonicalResidual.TwoTerminal.SignedExtension.P_eq_NP_if_residual_decider
