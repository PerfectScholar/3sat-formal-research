import ResidualNAESharedSelectorsNative

/-! Mixed clauses, swapped occurrences, and the boundary of violation-count preservation. -/
namespace CanonicalResidual.NAE.SharedSelectors

open Cslib.Logic.PL Cslib.Complexity

def mixedFormula : CNF Nat :=
  [[(0,true),(1,false),(2,true)],
   [(1,false),(0,true),(3,false)],
   [(0,true),(1,false),(4,true)],
   [(2,false),(3,true)],[(7,false)]]

theorem mixed_shared :
    keys mixedFormula = [((0,true),(1,false))] ∧ (compile mixedFormula).length = 6 := by
  decide +kernel

theorem mixed_has_cut : cutInstance mixedFormula ∈ CutSAT := by
  apply (cut_exact mixedFormula).mpr
  refine ⟨by decide +kernel,fun v => v == 0,?_⟩
  decide +kernel

theorem fano_has_no_new_selectors :
    keys NAE.fano = [] ∧ (compile NAE.fano).length = 14 := by
  decide +kernel

private def repeatedPair : CNF Nat :=
  [[(0,true),(1,true),(2,true)],[(1,true),(0,true),(3,true)]]

theorem sharing_can_change_violation_counts :
    (repeatedPair.countP fun r => !(r.eval (fun _ => false))) = 2 ∧
    ((compile repeatedPair).countP fun r =>
      !((r.eval (fun _ => false)) && (r.eval (fun _ => true)))) = 1 := by
  decide +kernel

end CanonicalResidual.NAE.SharedSelectors
