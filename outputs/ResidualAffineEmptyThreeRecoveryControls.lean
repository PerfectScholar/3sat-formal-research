import ResidualAffineEmptyThreeRecovery
import ResidualAffineEmptyThreePaddingPigeonhole
import ResidualChainMatchingPigeonhole

namespace CanonicalResidual.AffineEmptyThreeEncoding.Recovery

open Cslib.Logic.PL
open CanonicalResidual.FourLiteralReturn.BinaryReturn.UnitSimulation.Resolution.Controls (pigeonhole)
open CanonicalResidual.PinSummary.ExteriorScope.SharedBinaryProbeClosure

set_option maxHeartbeats 700000
set_option maxRecDepth 20000

theorem pigeonhole_recovered {m n : Nat} {f : CNF Nat} (permutation : f.Perm (Padding.family m n)) :
    recover f = some (pigeonhole m n) := recover_build (Padding.pigeonhole_shape m n) permutation

theorem rejects_pigeonhole_image {m n : Nat} {f : CNF Nat} (crowded : n < m)
    (permutation : f.Perm (Padding.family m n)) : run f = some false := by
  have denied : ChainMatching.reject (pigeonhole m n) = true :=
    ChainMatching.extended_pigeonhole_rejects ⟨Encodable.encode,Encodable.encode_injective⟩ crowded
  simp [run,rejects,pigeonhole_recovered permutation,denied]

theorem separates_mixed_on_family {m n : Nat} (crowded : n < m) (wide : 5 < n) :
    run (Padding.family m n) = some false ∧ AffineFeedback.run (Padding.family m n) = none :=
  ⟨rejects_pigeonhole_image crowded (List.Perm.refl _),Padding.family_mixed_declines crowded wide⟩

theorem reversed_seven_pigeons_six_holes :
    recover (Padding.family 7 6).reverse = some (pigeonhole 7 6) ∧
    run (Padding.family 7 6).reverse = some false :=
  ⟨pigeonhole_recovered (List.reverse_perm _),rejects_pigeonhole_image (by decide) (List.reverse_perm _)⟩

theorem seven_pigeons_rows : (Padding.family 7 6).length = 1050 ∧ (pigeonhole 7 6).length = 182 :=
  ⟨Padding.exact_seven_pigeons_six_holes_count,by decide +kernel⟩

end CanonicalResidual.AffineEmptyThreeEncoding.Recovery
