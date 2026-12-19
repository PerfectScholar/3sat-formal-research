import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitAssembly
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitUnitCoefficient
import ResidualNAEQuadraticCliqueSymmetricPairDegreeSplitBoundedNative

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native

open Cslib Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime
open Iteration (Feasible)

set_option maxHeartbeats 1900000
set_option maxRecDepth 15700
attribute [local irreducible] ComputableInPolyTime

private abbrev E := encEnergy
private abbrev F := Activation.encFrame
private abbrev U := encUnary

def formulaInput (f : CNF Nat) : Nat × Model :=
  (activatedMassCap (4*(Residual.source f).1),activateEnergy (Budget.normalize (Residual.source f).2))

theorem formula_input_poly : ComputableInPolyTime formulaInput encCNF encCappedModel := by
  let count := (fst U E).comp Residual.source_poly
  let initial := (snd U E).comp Residual.source_poly
  let cap := activated_mass_budget_poly.comp (unary_mul' (const 4) count)
  let normalized := Recover.normalize_poly.comp initial
  exact cap.prod (activate_energy_poly.comp normalized)

theorem unit_formula_frame_poly : ComputableInPolyTime unitFormulaFrame encCNF F := by
  apply (capped_frame_poly.comp formula_input_poly).of_enc_eq
  intro f
  exact congrArg F (capped_frame_exact _ (unit_formula_mass_cap f)).symm

def LowCoefficientFrame (q : Energy × List Key) : Prop :=
  SparseFrame q ∧
    (∀ r ∈ q.1.2, r.2.natAbs ∈ ([1,2,4] : List Nat)) ∧
      (∀ r ∈ (Budget.normalize q.1).2, r.2.natAbs ≤ 112)

theorem unit_formula_low_coefficients (f : CNF Nat) : LowCoefficientFrame (unitFormulaFrame f) :=
  ⟨unit_formula_frame_sparse f,unit_frame_row_weights _,unit_normalized_coefficient_bound _⟩

def LowCoefficientFeasible : Set (Energy × List Key) := {q | LowCoefficientFrame q ∧ Feasible q.1}

theorem low_coefficient_hard : NPHard F LowCoefficientFeasible := by
  apply NAEEUThreeSAT_npHard.trans
  refine ⟨unitFormulaFrame,unit_formula_frame_poly,?_⟩
  intro f
  exact (unit_formula_frame_exact f).symm.trans
    ⟨fun sat => ⟨unit_formula_low_coefficients f,sat⟩,And.right⟩

theorem arbitrary_threeSAT_low_coefficient_image : ∃ red : CNF Nat → Energy × List Key,
    ComputableInPolyTime red encCNF F ∧
      ∀ f, LowCoefficientFrame (red f) ∧ (f ∈ ThreeSAT ↔ Feasible (red f).1) := by
  obtain ⟨nae,cost,correct⟩ := NAEEUThreeSAT_npHard encCNF ThreeSAT ThreeSAT_npComplete.1
  exact ⟨unitFormulaFrame ∘ nae,unit_formula_frame_poly.comp cost,fun f =>
    ⟨unit_formula_low_coefficients _,(correct f).trans (unit_formula_frame_exact _).symm⟩⟩

theorem P_eq_NP_of_low_coefficient_solver (solve : (Energy × List Key) → Bool)
    (cost : ComputableInPolyTime solve F encBool)
    (correct : ∀ q, LowCoefficientFrame q → (solve q = true ↔ Feasible q.1))
    {α : Type} (enc : α ↪ List Bool) : P enc = NP enc := by
  apply NAEEUThreeSAT_npComplete.P_eq_NP_of_mem_P _ enc
  exact ⟨solve ∘ unitFormulaFrame,cost.comp unit_formula_frame_poly,fun f =>
    ((correct _ (unit_formula_low_coefficients f)).trans (unit_formula_frame_exact f)).symm⟩

theorem coefficient_cap_controls :
    Feasible (cappedFrame (5,pairedModel (-3))).1 ∧ ¬Feasible (cappedFrame (2,pairedModel (-3))).1 := by
  have ample := capped_frame_exact (pairedModel (-3)) (by decide : magnitude (pairedModel (-3)) ≤ 5)
  have short : cappedFrame (2,pairedModel (-3)) = cappedFrame (4,pairedModel (-2)) := by
    apply congrArg (fun xs => compileFrame (packetModel xs))
      (show cappedPackets (2,pairedModel (-3)) = cappedPackets (4,pairedModel (-2)) by decide)
  have enough := capped_frame_exact (pairedModel (-2)) (by decide : magnitude (pairedModel (-2)) ≤ 4)
  rw [ample,short,enough]
  exact opposite_unit_frames

#print axioms formula_input_poly
#print axioms unit_formula_frame_poly
#print axioms unit_formula_low_coefficients
#print axioms low_coefficient_hard
#print axioms arbitrary_threeSAT_low_coefficient_image
#print axioms P_eq_NP_of_low_coefficient_solver
#print axioms coefficient_cap_controls

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation.DegreeSplit.TerminalSpines.Native
