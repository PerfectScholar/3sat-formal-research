import ResidualThreeAnchorCubeBarrier
import ResidualTwoAnchorCubePeel

namespace CanonicalResidual.ThreeAnchorCube

open Cslib.Logic.PL
open SemanticSupport

theorem matched_two_port_comparison {n : Nat} (several : 2 ≤ n) (f : CNF Nat) :
    let old := PortedLinearPadding.OnePort.image (TwoAnchorCube.block n (by omega)) f
    (TwoPortNeutral.prepare 25 old).length + 36*n*f.numVars ≤ old.length ∧
      TwoPortNeutral.prepare 25 (image n f) = image n f := by
  exact ⟨TwoAnchorCube.clauses_removed_at_25 n (by omega) f,
    two_port_fixed (by omega) (by omega) f⟩

end CanonicalResidual.ThreeAnchorCube
