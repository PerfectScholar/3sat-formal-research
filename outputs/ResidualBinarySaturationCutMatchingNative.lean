
import ResidualBinarySaturationCutMatching
import ResidualBinarySaturationCutScopesNative
import ResidualBinarySaturationRelationalPortsNative
import ResidualCompanionSquareRecoveryNative

namespace CanonicalResidual.LocalBinary.CutScopes

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open RelationalPorts (projectWith_poly)

set_option maxHeartbeats 1800000
attribute [local irreducible] ComputableInPolyTime

private theorem rejects_poly (k : Nat) : ComputableInPolyTime (rejects k) encCNF encBool := by
  have source : ComputableInPolyTime (prepare k) encCNF encCNF :=
    ((projectWith_poly k).comp (id'.prod (marks_poly k))).of_enc_eq (fun _ => rfl)
  have view : ComputableInPolyTime (reduced k) encCNF encCNF :=
    (ChainMatching.Layout.layout_poly.comp (ChainMatching.Layout.clean_poly.comp
      (CompanionCollapse.collapse_poly.comp (CompanionSquare.contract_poly.comp source)))).of_enc_eq (fun _ => rfl)
  exact (ChainMatching.reject_poly.comp view).of_enc_eq (fun _ => rfl)

private theorem rejectsThrough_poly (k : Nat) : ComputableInPolyTime (rejectsThrough k) encCNF encBool := by
  induction k with
  | zero => exact (rejects_poly 0).of_enc_eq (fun _ => rfl)
  | succ k ih => exact (bool_or' (rejects_poly (k+1)) ih).of_enc_eq (fun _ => rfl)

theorem run_poly (k : Nat) : ComputableInPolyTime (run k) encCNF (encOption encBool) :=
  ((rejectsThrough_poly k).ite (const (some false)) ThreePin.run_poly).of_enc_eq (fun _ => rfl)

#print axioms run_poly

end CanonicalResidual.LocalBinary.CutScopes
