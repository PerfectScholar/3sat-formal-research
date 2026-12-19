import ResidualSplitPathSubsumption
import ResidualSemanticSupportParityCatalogExamples

namespace CanonicalResidual.SemanticSupport.SplitPath.Subsumption.Controls

open Cslib.Logic.PL Cslib.Complexity

private def ports : List Nat := [17,2,105,31]

private def source : CNF Nat := ParityCatalog.block ports false ++ ParityCatalog.block ports true

private def pristine : CNF Nat := toThreeSAT source

private def newReads : CNF Nat :=
  (SplitPath.candidates pristine).map fun v => [(1000,true),(v,true),(2000,false)]

private def pad (withUnit : Bool) : CNF Nat :=
  (if withUnit then [[(1000,true)]] else []) ++ newReads ++ pristine

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem absorbed_reads_strictly_extend_entry :
    ((pad true).all fun r => r.length ≤ 3) = true ∧
    SplitPath.attempt (pad true) = none ∧ attempt (pad true) = some false := by
  decide +kernel

theorem reordered_copies_strictly_extend_entry :
    SplitPath.attempt (pristine.map List.reverse ++ pristine) = none ∧
      attempt (pristine.map List.reverse ++ pristine) = some false := by
  decide +kernel

theorem unabsorbed_reads_still_block_entry :
    ((pad false).all fun r => r.length ≤ 3) = true ∧
    SplitPath.attempt (pad false) = none ∧ attempt (pad false) = none := by
  decide +kernel

theorem unabsorbed_reads_still_unsatisfiable : ¬(pad false).Satisfiable := by
  have known : SplitPath.attempt pristine = some false := by decide +kernel
  intro ⟨a,model⟩
  have core : pristine.eval a = true := by
    have all := (CNF.eval_eq_true_iff ..).mp model
    exact (CNF.eval_eq_true_iff ..).mpr (fun r hr => all r (by simp [pad,hr]))
  exact Bool.noConfusion ((SplitPath.attempt_sound known).mpr ⟨a,core⟩)

end CanonicalResidual.SemanticSupport.SplitPath.Subsumption.Controls
