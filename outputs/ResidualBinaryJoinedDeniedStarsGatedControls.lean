import ResidualBinaryJoinedDeniedStarsGatedLimit

namespace CanonicalResidual.BinaryJoinedDeniedStars.GatedImage.Controls

open Cslib.Logic.PL Cslib.Complexity

set_option maxRecDepth 19500
set_option maxHeartbeats 3900000

def contrast (positive : Bool) : Rows := [[(0,true)],[(0,positive)]]

private theorem positive_yes : contrast true ∈ ThreeSAT := by
  refine ⟨?_,fun _ => true,by decide +kernel⟩
  intro r hr
  obtain rfl : r = [(0,true)] := by simpa [contrast] using hr
  decide

private theorem negative_no : contrast false ∉ ThreeSAT := by
  rintro ⟨_,a,model⟩
  have yes := (CNF.eval_eq_true_iff ..).mp model [(0,true)] (by decide)
  have no := (CNF.eval_eq_true_iff ..).mp model [(0,false)] (by decide)
  simp [Clause.eval_cons,Clause.eval_nil,Literal.eval] at yes no
  exact Bool.false_ne_true (no.symm.trans yes)

theorem same_packet_opposite_exact_head :
    packet (gather (image (contrast true))) head = packet (gather (image (contrast false))) head ∧
    (image (contrast true)).Satisfiable ∧ (image (contrast false)).Satisfiable ∧
    ¬ ImpliesHead (image (contrast true)) ∧ ImpliesHead (image (contrast false)) := by
  refine ⟨(image_packet_constant _).trans (image_packet_constant _).symm,image_sat _,image_sat _,?_,?_⟩
  · exact fun exactHead => (image_head_iff _).mp exactHead positive_yes
  · exact (image_head_iff _).mpr negative_no

theorem tested_after_marker_unit :
    TwoSAT.solve (BinaryOneHotShortening.base (afterUnit (contrast true))) = true ∧
    TwoSAT.solve (BinaryOneHotShortening.base (afterUnit (contrast false))) = true := by
  exact ⟨after_unit_binary_sat _,after_unit_binary_sat _⟩

#print axioms same_packet_opposite_exact_head
#print axioms tested_after_marker_unit

end CanonicalResidual.BinaryJoinedDeniedStars.GatedImage.Controls
