import ResidualWidePairFeedbackBoundaryHardness

namespace CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree
open Padding (Gadget Shape)

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

def small : CNF Nat := [[(0,true),(1,false),(2,true)]]

private theorem smallShape : Shape small :=
  (sourceShapeCheck_exact small).mp (by decide +kernel)

theorem small_feedback_empty :
    ConditionalCapacity.Feedback.close (ConditionalCapacity.Feedback.prepare (pad small)) = [] :=
  pad_feedback_fixed smallShape

theorem small_hits_prior (k cap : Nat) :
    decideCNF k cap (pad small) = TwoWideBinaryClosure.Prior.decideCNF k cap (pad small) :=
  (decideCNF_agrees k cap _).trans (pad_portfolio_eq_prior smallShape k cap)

attribute [local irreducible] reduce

theorem matched_images (g : Gadget) :
    (reduce g []).Satisfiable ∧ ¬ (reduce g [[]]).Satisfiable ∧
      ConditionalCapacity.Feedback.closedFormula (reduce g []) = reduce g [] ∧
      ConditionalCapacity.Feedback.closedFormula (reduce g [[]]) = reduce g [[]] := by
  refine ⟨(reduce_sat g []).mpr ?_,fun bad => ?_,reduce_feedback_fixed g [],reduce_feedback_fixed g [[]]⟩
  · exact ⟨by simp,fun _ => false,by simp⟩
  · have invalid := (reduce_sat g [[]]).mp bad
    simp [ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil] at invalid

#eval do
  let f := pad small
  let intact := recognizes f
  let shortened := recognizes (f.dropLast)
  let flags := [[(1,true),(8,true)],[(1,true),(2,true)]].map fun q =>
    UnitDenial.declineCheck (f,q)
  if !intact || shortened || flags != [true,true] then
    throw (IO.userError s!"Unexpected guard flags: {repr (intact,shortened,flags)}")
  IO.println "The intact image is recognized. Deleting a clause from its padding is rejected by the reconstruction check."
  IO.println "The unit-free denial and the unit-producing denial both have checked abstention."

end CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks.FeedbackPadding.Replay

