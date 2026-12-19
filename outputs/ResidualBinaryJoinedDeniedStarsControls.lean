import ResidualBinaryJoinedDeniedStarsEntry
import ResidualBinaryHeadBundlesControls

namespace CanonicalResidual.BinaryJoinedDeniedStars.Controls

open Cslib.Logic.PL Cslib.Complexity
open BinaryHeadBundles (Head clause)
open BinaryHeadBundles.Controls (crossing sharedHead)

set_option maxRecDepth 19500
set_option maxHeartbeats 4200000

private def single (f : Rows) (h : Head) (l : Lit) : Rows :=
  let d := gather f
  (d.1 ++ read d.2 l) ++ [[h.1.negate],[h.2.negate]]

private def turned : Rows :=
  [[(0,true),(1,true),(2,true)],[(0,true),(2,false),(3,true)],[(1,true),(2,false),(3,true)]]

theorem crossing_needs_both_stars :
    BinaryHeadBundles.run crossing = crossing ∧
    TwoSAT.solve (single crossing sharedHead sharedHead.1) = true ∧
    TwoSAT.solve (single crossing sharedHead sharedHead.2) = true ∧
    refuses (gather crossing) sharedHead = true ∧
    (sweep crossing).head? = some (clause sharedHead) := by
  exact ⟨BinaryHeadBundles.Controls.cross_head_consequence_survives_as_an_unlearned_binary_clause.1,
    by decide +kernel, by decide +kernel, by decide +kernel,
    beq_iff_eq.mp (by decide +kernel)⟩

theorem turning_one_tail_restores_the_joint_model :
    TwoSAT.solve (single turned sharedHead sharedHead.1) = true ∧
    TwoSAT.solve (single turned sharedHead sharedHead.2) = true ∧
    refuses (gather turned) sharedHead = false := by
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem independent_triple_is_outside_the_packet :
    packet (gather (crossing ++ [[(4,true),(5,true),(6,true)]])) sharedHead =
      packet (gather crossing) sharedHead := by
  exact beq_iff_eq.mp (by decide +kernel)

#print axioms crossing_needs_both_stars
#print axioms turning_one_tail_restores_the_joint_model
#print axioms independent_triple_is_outside_the_packet

end CanonicalResidual.BinaryJoinedDeniedStars.Controls
