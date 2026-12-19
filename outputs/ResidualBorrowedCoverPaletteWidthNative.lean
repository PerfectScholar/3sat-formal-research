import ResidualBorrowedCoverPaletteWidthBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeBinaryPrimitives

namespace CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth

open Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

set_option maxRecDepth 19500
set_option maxHeartbeats 450000

def byDimensions (p : Nat × Nat) : Bool :=
  decide (p.1 ≤ p.2)

def byInventories (p : List Nat × List Nat) : Bool :=
  byDimensions (p.1.dedup.length,p.2.dedup.length)

theorem dimensions_exact (m n : Nat) :
    byDimensions (m,n) = reaches m (quotaBoard m n) := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (quota_matching_iff m n).symm

theorem dimension_decision_exact (m n : Nat) :
    byDimensions (m,n) = true ↔
      ∃ xs, Full (left m) (privateBoard m n) xs ∧ Safe (table m n) xs :=
  decide_eq_true_iff.trans (safe_matching_iff m n).symm

theorem dimensions_poly :
    ComputableInPolyTime byDimensions (encPair encNat encNat) encBool :=
  binary_le

theorem inventories_poly :
    ComputableInPolyTime byInventories (encPair (encList encNat) (encList encNat)) encBool := by
  let count := unary_to_binary.comp ((length_list encNat).comp (AutarkyProfile.dedup_poly encNat))
  exact dimensions_poly.comp ((count.comp (fst (encList encNat) (encList encNat))).prod
    (count.comp (snd (encList encNat) (encList encNat))))

theorem inventories_exact (p : List Nat × List Nat) :
    byInventories p = true ↔
      ∃ xs, Full (left p.1.dedup.length) (privateBoard p.1.dedup.length p.2.dedup.length) xs ∧
        Safe (table p.1.dedup.length p.2.dedup.length) xs :=
  dimension_decision_exact p.1.dedup.length p.2.dedup.length

theorem three_rows_two_colors :
    cut (table 3 2) 3 (privateBoard 3 2) = privateBoard 3 2 ∧
    reaches 3 (privateBoard 3 2) = true ∧ byDimensions (3,2) = false := by
  refine ⟨original_cut_retains_all 3 2 (by decide), ?_, by decide +kernel⟩
  have full := reaches_exact (private_scope 3 2)
  rw [left_length] at full
  exact full.mpr ⟨_,selected_full (fun _ => (0 : Fin 2))⟩

theorem four_rows_three_colors :
    (∀ pins : List (Cell 4 3), Valid pins → pins.length ≤ 2 → CanExtendAndAvoid pins) ∧
    (∃ pins : List (Cell 4 3), Valid pins ∧ pins.length = 3 ∧ ¬ CanAvoid pins) ∧
    byDimensions (4,3) = false := by
  have obstruction := arbitrary_width_obstruction 2
  exact ⟨obstruction.1,obstruction.2.1,by decide +kernel⟩

#print axioms dimensions_exact
#print axioms dimension_decision_exact
#print axioms dimensions_poly
#print axioms inventories_poly
#print axioms inventories_exact
#print axioms three_rows_two_colors
#print axioms four_rows_three_colors

end CanonicalResidual.SettledCutBarriers.CyclicWindow.RelativeBinary.ConditionalPeriod.SharedMask.ArmImage.GuardRepair.TwoEdgePaths.Orientation.Component.Bridge.DirectedPortMask.ThreatClosure.CapacityBranch.Recovery.Signed.Borrowed.Cached.Reachable.Synthesis.Dominance.OneOmission.ConflictKernel.Realization.Flexible.Recomputed.FrameProtection.Recognized.Stars.BoundedElimination.Pairs.Separated.Blocks.CoverGraph.Choice.Oriented.Resources.SupportedMatching.Regions.SharedNeighborhood.NeighborhoodCut.PaletteWidth
