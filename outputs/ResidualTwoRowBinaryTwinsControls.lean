import ResidualTwoRowBinaryTwinsBarrier

namespace CanonicalResidual.Twin.BinaryConsequences.Controls

open Cslib.Logic.PL
open AffineSignalProjection.Dependence.ExteriorPeel.Relative.MixedSummary.SupportColour.CliquePeel

set_option maxRecDepth 13000
set_option maxHeartbeats 4400000

def paired (same : Bool) : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(2,false),(0,true),(1,same)]]

private def body : Clause Nat := [(0,true),(1,true)]

theorem same_body_controls (same : Bool) : learn (paired same) = if same then [body] else [] := by
  cases same <;> decide +kernel

theorem fold_controls (same : Bool) : foldRows (paired same) = if same then [body] else paired false := by
  cases same <;> decide +kernel

theorem semantic_controls : body ∈ SemanticSupport.PairLearning.fresh (paired true) ∧
    SemanticSupport.PairLearning.fresh (paired false) = [] := by decide +kernel

theorem prior_declines (cap : Nat) (same : Bool) : Core.BinaryMinimum.solveCNF cap (paired same) = none := by
  have result : Core.BinaryMinimum.finish (paired same) = none := by cases same <;> decide +kernel
  have recognize : Entry.recognize (paired same) = none := by cases same <;> decide +kernel
  simp [Core.BinaryMinimum.solveCNF,result,Core.BinaryMinimum.fromSource,recognize]

theorem portfolio_controls (cap : Nat) (same : Bool) :
    solveCNF cap (paired same) = if same then some true else none := by
  cases same
  · have result : run (paired false) = none := by decide +kernel
    simp [solveCNF,result,prior_declines]
  · have result : run (paired true) = some true := by decide +kernel
    simp [solveCNF,result]

end CanonicalResidual.Twin.BinaryConsequences.Controls
