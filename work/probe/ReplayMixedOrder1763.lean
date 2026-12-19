import ModThreeMixedPairConfluence
import ReplayMixedPair1762

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Order.Replay

open Cslib.Logic.PL
open CoordinateMasks (coordinates)
open Signatures (trace)
open CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Replay (input)

attribute [local irreducible] FeedbackPairs.close FeedbackPairs.step

private def base : System := coordinates input.width (trace input.width input.rows)
private def prepared := Relative.Feedback.setup input.width base
private theorem width : Width input.width base := PairMasks.coordinate_width _ _

private def first : Clause Nat := [(0,true),(1,true)]
private def second : Clause Nat := [(2,false),(3,true)]
private def unchanged : Clause Nat := [(2,true),(3,true)]
private def positive : CNF Nat := [first,second]
private def control : CNF Nat := [first,unchanged]

private theorem original_clears : (FeedbackPairs.close prepared positive).2 = [] :=
  FeedbackPairs.Replay.positive_clears

private theorem original_control : FeedbackPairs.close prepared control = ([],control) :=
  FeedbackPairs.Replay.control_fixed_point

theorem swapped_positive_clears : (FeedbackPairs.close prepared [second,first]).2 = [] := by
  have same : positive.toFinset = ([second,first] : CNF Nat).toFinset := by decide +kernel
  have comparison := (close_same_clauses (n := input.width) (base := base) width same).2
  have origin : (FeedbackPairs.close prepared positive).2.toFinset = ∅ :=
    (List.toFinset_eq_empty_iff _).mpr original_clears
  exact (List.toFinset_eq_empty_iff _).mp (comparison.symm.trans origin)

theorem duplicated_control_residual : (FeedbackPairs.close prepared [unchanged,first,unchanged]).2.toFinset =
    control.toFinset := by
  have same : control.toFinset = ([unchanged,first,unchanged] : CNF Nat).toFinset := by decide +kernel
  have comparison := (close_same_clauses (n := input.width) (base := base) width same).2
  exact comparison.symm.trans (congrArg (fun s : Relative.Feedback.State => s.2.toFinset) original_control)

theorem duplicated_control_context (a : Nat → Bool) :
    (context prepared (FeedbackPairs.close prepared [unchanged,first,unchanged])).eval a = true ↔
      (context prepared (FeedbackPairs.close prepared control)).eval a = true := by
  have same : control.toFinset = ([unchanged,first,unchanged] : CNF Nat).toFinset := by decide +kernel
  exact ((close_same_clauses (n := input.width) (base := base) width same).1 a).symm

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.PairHull.FeedbackPairs.Order.Replay
