import ResidualCNFParityEliminationMatchingSignedQuotientNative
import ResidualCNFParityEliminationMatchingOccurrenceRank

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient

open Cslib.Logic.PL
open CanonicalResidual.SemanticSupport

set_option maxHeartbeats 350000
set_option maxRecDepth 12500

private def units (b : Bool) : CNF Nat := [[(0,true)],[(0,b)]]

private theorem units_width (b : Bool) : WidthThree (units b) := by
  intro r used
  simp only [units,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl <;> simp

private theorem units_repeated (b : Bool) : RepeatedNames (units b) := by
  intro v used
  have name : v = 0 := by simpa [units,CNF.vars] using used
  subst v
  simp [units,CNF.vars]

theorem sign_controls_deficit_declines (b : Bool) :
    deficitProbe 1 (boundedImage (units b)) = none := by
  have test := repeated_source_cap_exact (units_width b) (units_repeated b) 1
  have tooSmall : decide ((units b).length ≤ 1) = false := rfl
  rw [tooSmall,solveThreeSATAtDeficit] at test
  cases result : deficitProbe 1 (boundedImage (units b)) with
  | none => rfl
  | some b => simp [result] at test

theorem sign_controls_contract (b : Bool) :
    (formula (boundedImage (units b))).numVars = 2 ∧
      (BinaryQuotient.prepare (formula (boundedImage (units b)))).numVars = 1 := by
  cases b <;> decide +kernel

theorem sign_controls_decide :
    probe (boundedImage (units true)) = some true ∧
      probe (boundedImage (units false)) = some false := by
  decide +kernel

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Matching.Hardness.Bounded.ComponentDeficit.SignedQuotient
