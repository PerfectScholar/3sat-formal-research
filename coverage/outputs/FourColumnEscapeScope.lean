import FourColumnDisjointFixedPoint
import ConflictFanoutCap

namespace CanonicalResidual.Coverage.FourColumnDisjointExceptions

open Cslib.Logic.PL Cslib.Complexity ProjectionWidth SemanticSupport
open ChoiceCapacity.Transversal.Deficit

theorem four_row_core_answers : DirectRecognition.normalizedSolve 0 formula = some true := by
  have unblocked : DirectRecognition.blockedBase formula = false := by
    cases h : DirectRecognition.blockedBase formula
    · rfl
    · have sat : (BinaryAffine.binaryCore formula).Satisfiable := by
        rw [core_eq]
        exact ⟨fun _ => false,by decide +kernel⟩
      exact ((DirectRecognition.base_blocked_iff formula).mp h sat).elim
  have run : HallProbe.Induced.solveTrim 0 input = some true := by decide +native
  simp only [DirectRecognition.normalizedSolve,normalized_id,DirectRecognition.solve,
    unblocked,Bool.false_eq_true,ite_false,actual_direct_input,Option.bind_some,run]

end CanonicalResidual.Coverage.FourColumnDisjointExceptions

namespace CanonicalResidual.Coverage.FourColumnEscapeScope

open Cslib.Logic.PL Cslib.Complexity SemanticSupport

/-- In the broad reading of "no verified core decision route", this is the
negation of the requested escape condition. No uniform fixed cap or membership
in the four columns is asserted. -/
theorem every_source_has_verified_adaptive_cap_route (f : CNF Nat) :
    ∃ cap b, ConflictFanout.query cap f = some b ∧ (b = true ↔ f ∈ ThreeSAT) := by
  obtain ⟨b,hit,correct⟩ := ConflictFanout.total_at_row_count f
  exact ⟨_,b,hit,correct⟩

theorem no_escape_from_all_caps {r : CNF Nat}
    (no : ∀ cap, ConflictFanout.query cap r = none) : False := by
  obtain ⟨cap,b,hit,_⟩ := every_source_has_verified_adaptive_cap_route r
  rw [no cap] at hit
  cases hit

end CanonicalResidual.Coverage.FourColumnEscapeScope

#print axioms CanonicalResidual.Coverage.FourColumnDisjointExceptions.four_row_core_answers
#print axioms CanonicalResidual.Coverage.FourColumnEscapeScope.every_source_has_verified_adaptive_cap_route
