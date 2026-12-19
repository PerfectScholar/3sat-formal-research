import ResidualAffinePhaseMaskFeedback
import ResidualAffinePhaseMaskPairConfluence

namespace CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback

open Cslib.Logic.PL Cslib.Complexity
open AffineRows (Eqn)
open Cofactor (Assignment)

def separateTriangle : Query :=
  ([],PairHalf.Saturation.triangle.2 ++ [[(4,true),(5,true),(6,true)]])

theorem separate_triangle_residual : (step separateTriangle).2 = [[(4,true),(5,true),(6,true)]] := by
  decide +kernel

theorem strict_board_without_shortening :
    (∃ a : Assignment, separateTriangle.1.Holds a ∧ ¬ (step separateTriangle).1.Holds a) ∧
      MinimumClause.normalize (step separateTriangle) = step separateTriangle := by
  have link : (⟨[1,2],false⟩ : Eqn) ∈ (step separateTriangle).1 := by decide +kernel
  refine ⟨⟨fun n => n == 1,fun e he => (List.not_mem_nil he).elim,?_⟩,by decide +kernel⟩
  intro board
  have impossible := board _ link
  change true = false at impossible
  cases impossible

end CanonicalResidual.PhaseJoin.AffineDenialFusion.PhaseCover.Adaptive.PhaseTransfer.Exact.Factors.Feedback
