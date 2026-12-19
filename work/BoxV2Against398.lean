import BoxV2Irregular
import ResidualNAESharedSelectors

namespace CanonicalResidual.Coverage.BoxV2Irregular.SharedSelectorAudit

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.NAE.SharedSelectors

private theorem width : widthCheck formula = true := by decide +kernel
private theorem source_length : formula.length = 40 := by decide +kernel
private theorem selector_length : (keys formula).length = 7 := by decide +kernel

theorem exact_cut_form :
    (keys formula).length = 7 ∧ (compile formula).length = 47 ∧
      (cutInstance formula).1.length = 423 ∧ (cutInstance formula).2 = 188 := by
  have rows : (compile formula).length = 47 := by
    rw [compile,ite_eq_left width,row_count,source_length,selector_length]
  refine ⟨selector_length,rows,?_,?_⟩
  · rw [cut_size width,source_length,selector_length]
  · change 4 * (compile formula).length = _
    rw [rows]

theorem cut_has_model_from_source : cutInstance formula ∈ CutSAT := by
  apply (cut_exact formula).mpr
  exact ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp width r hr),model⟩

end CanonicalResidual.Coverage.BoxV2Irregular.SharedSelectorAudit

#print axioms CanonicalResidual.Coverage.BoxV2Irregular.SharedSelectorAudit.exact_cut_form
#print axioms CanonicalResidual.Coverage.BoxV2Irregular.SharedSelectorAudit.cut_has_model_from_source
