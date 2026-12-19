import ResidualNAEQuadraticCliqueSymmetricPairActivationImage

namespace CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation

open Cslib.Complexity
open Iteration (Feasible evalInteger)

theorem opposite_partition_controls :
    PureDifferenceFrame (image [1,1]) ∧ PureDifferenceFrame (image [1]) ∧
      ¬SoundContraction (image [1,1]) ∧ SoundContraction (image [1]) := by
  refine ⟨image_pure_difference _,image_pure_difference _,?_,?_⟩
  · have yes : [1,1] ∈ Partition := by
      rw [mem_Partition_iff_sublist]
      exact ⟨[1],(List.Sublist.refl [1]).cons 1,by decide⟩
    exact fun sound => (image_sound_iff _).mp sound yes
  · apply (image_sound_iff _).mpr
    rw [mem_Partition_iff_sublist]
    rintro ⟨ys,_,eq⟩
    change 2*ys.sum = 1 at eq
    omega

private def witness (v : Nat) : Bool :=
  [0,2,4,8,10,14,16,21,24].contains v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem executed_negative_witness : evalInteger (image [1,1]).1.2 witness =
    (image [1,1]).1.1 - 3 := by decide

#eval ((image [1,1]).2.length,(image [1,1]).1.1,evalInteger (image [1,1]).1.2 witness,
  evalInteger (image [1,1]).1.2 (fun _ => false))

#print axioms opposite_partition_controls
#print axioms executed_negative_witness

end CanonicalResidual.NAE.QuadraticStar.Batch.CliqueBalance.SymmetricPair.Activation
