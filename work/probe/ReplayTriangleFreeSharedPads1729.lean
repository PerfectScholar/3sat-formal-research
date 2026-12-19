import ResidualScopeGuardStarTriangleFreeSharedBound
import ResidualWidePairFeedbackFrameBoundary

namespace CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Replay

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.WidePairSupport.Capacity.SeparatedMenus.QuietBlocks

private def separate : CNF Nat := [[(0,true),(1,true),(2,true)],[(3,false),(4,true),(5,true)]]
private def repeatName : CNF Nat := [[(0,true),(1,true),(2,true)],[(0,false),(4,true),(5,true)]]

theorem disjoint_reuses_three :
    (palette (colour separate) separate).length = 3 := by decide +kernel

theorem repeated_name_needs_four :
    (palette (colour repeatName) repeatName).length = 4 := by decide +kernel

theorem disjoint_row_counts (g : Padding.Gadget) :
    (compress g separate).length = 8+3*g.formula.length ∧
    (Encoding.encode g separate).length = 8+6*g.formula.length := by
  constructor
  · rw [compress,SharedPads.encode_rows,disjoint_reuses_three]
    rfl
  · rw [Encoding.encode_rows]
    change (4+3*g.formula.length)*2 = _
    omega

theorem one_colour_breaks_geometry (g : Padding.Gadget) :
    ¬ Padding.Shape (SharedPads.encode g (fun _ => 0) separate) := by
  intro shape
  let r : Clause Nat := [(0,true),(1,true),(2,true)]
  let s : Site := ((r,0),0)
  let t : Site := ((r,0),1)
  have a : s ∈ sites separate := by decide +kernel
  have b : t ∈ sites separate := by decide +kernel
  have diff : s ≠ t := by decide +kernel
  exact ((proper_of_shape shape) s a t b diff rfl).1 rfl

theorem compact_matched_images (g : Padding.Gadget) :
    (compactThreeSAT g []).Satisfiable ∧ ¬ (compactThreeSAT g [[]]).Satisfiable := by
  constructor
  · exact (compactThreeSAT_exact g []).mpr ⟨by simp,fun _ => false,by simp⟩
  · intro yes
    have dead := (compactThreeSAT_exact g [[]]).mp yes
    simp [ThreeSAT,CNF.Satisfiable,CNF.eval_cons,Clause.eval_nil] at dead

theorem four_block_portfolio_still_declines (g : Padding.Gadget) (f : CNF Nat) (k cap : Nat) :
    CanonicalResidual.WidePairSupport.IndexedProbing.Closure.decideCNF
      k cap (FeedbackPadding.pad (compactThreeSAT g f)) = none := by
  exact FeedbackPadding.FrameBoundary.recognized_declines
    (FeedbackPadding.recognizes_pad (compactThreeSAT_shape g f)) k cap

#eval ((palette (colour separate) separate).length,(palette (colour repeatName) repeatName).length)

end CanonicalResidual.PinSummary.ExteriorScope.GuardMiddleCut.StarConsequences.PooledUnits.TriangleFree.Encoding.SharedPads.Replay

