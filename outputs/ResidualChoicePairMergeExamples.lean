import ResidualChoicePairMergeNative
import ResidualChoiceSingleBlockerExamples

namespace CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback

open Cslib.Logic.PL Cslib.Complexity
open SingleBlocker (control fromThreeSAT collapsed normalize)

private theorem control_clean (b : Bool) : clean (normalize (control b)) = control b := by
  cases b <;> decide +kernel

private theorem control_terminal (b : Bool) : terminal (control b) = some b := by
  cases b <;> decide +kernel

theorem control_compression (b : Bool) :
    (project (fromThreeSAT (control b))).length = 22 ∧
      ∃ g, recover (project (fromThreeSAT (control b))) = some g ∧ g.length = 4 := by
  refine ⟨SingleBlocker.matched_size b,control b,?_,rfl⟩
  rw [recover_compiled,control_clean]

theorem both_controls_decided (b : Bool) :
    solveChoices (fromThreeSAT (control b)) = some b := by
  have legal := shape_exact.mpr (SingleBlocker.fromThreeSAT_fits (control b)).toOriented
  rw [solveChoices_after_unknown legal (SingleBlocker.matched_decline b)]
  simp only [solve,recover_compiled,control_clean,Option.bind_some,control_terminal]

def badMerge : CNF Nat :=
  [[(ThreeSATThree.numberCopy (0,0,0),true)],[(ThreeSATThree.numberCopy (0,0,1),false)]]

theorem unproved_identification_skipped :
    merges badMerge = false ∧
    recover (collapsed badMerge) = some badMerge ∧ solve (collapsed badMerge) = some true := by
  have no : merges badMerge = false := by decide +kernel
  have read : recover (collapsed badMerge) = some badMerge := by
    simp only [recover,checked_collapsed,read_collapsed,no,Bool.false_eq_true,ite_true,ite_false]
  exact ⟨no,read,by rw [solve,read]; decide +kernel⟩

def isolatedTernary : CNF Nat := [[(0,true),(1,true),(2,true)]]

theorem genuine_ternary_remains :
    recover (project (fromThreeSAT isolatedTernary)) = some isolatedTernary ∧
    solveChoices (fromThreeSAT isolatedTernary) = none := by
  have exactRead : recover (project (fromThreeSAT isolatedTernary)) = some isolatedTernary :=
    (recover_compiled _).trans (by decide +kernel)
  have legal := shape_exact.mpr (SingleBlocker.fromThreeSAT_fits isolatedTernary).toOriented
  have old : run (fromThreeSAT isolatedTernary) = none := by
    have wide : narrow (collapsed (SingleBlocker.prepared isolatedTernary)) = false := by
      decide +kernel
    simp only [run,legal,ite_true,SingleBlocker.project_collapses,wide,Bool.false_eq_true,ite_false]
  refine ⟨exactRead,?_⟩
  rw [solveChoices_after_unknown legal old]
  simp only [solve,exactRead,Option.bind_some]
  decide +kernel

end CanonicalResidual.ProjectionWidth.ChoiceBipartite.SideProjection.PairReadback
