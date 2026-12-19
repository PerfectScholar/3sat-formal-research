import ResidualBinaryTorsoArticulationContraction
import ResidualBinaryTorsoArticulationCoverage

namespace CanonicalResidual.BinaryTorsoPath.Articulation.Contraction

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 2400000 in
theorem signedArms_replacements :
    contract (signedArms true,0) = [[(0,true)]] ∧
    contract (signedArms false,0) = [[]] := by
  exact ⟨rfl,rfl⟩

private def unresolvedArm : CNF Nat :=
  [(0,true),(1,true)] :: joinedRings.relabel (· + 1)

private def partialCase : CNF Nat := fixedArm 0 501 502 true ++ unresolvedArm

-- The known arm becomes a unit. The connected pair of rings in the
-- other arm remains in the residual.
#eval
  let q := (partialCase,0)
  let done := selected q
  let result := replace (q,done)
  (done.length, result == [[(0,true)]] ++ unresolvedArm,
    partialCase.length, result.length)

end CanonicalResidual.BinaryTorsoPath.Articulation.Contraction
