import ResidualFourLiteralCollapseNative
import ResidualDenseLinearPadding

namespace CanonicalResidual.FourLiteralCollapse.DenseFixture

open Cslib.Logic.PL

private def source : CNF Nat := DenseLinearPadding.table

set_option maxRecDepth 4500 in
theorem every_pair_stays_wide : (pairs source).all (fun p => !withinThree (projected source p.1 p.2)) = true := by
  decide +kernel

theorem pick_declines : pick source = none := by
  cases result : pick source with
  | none => rfl
  | some p =>
    have inside := List.mem_of_find?_eq_some result
    have remains := List.all_eq_true.mp every_pair_stays_wide p inside
    have admitted := List.find?_some (p := admits source) result
    have narrow := (Bool.and_eq_true_iff.mp admitted).2
    simp [narrow] at remains

theorem clause_count_can_drop : (projected source 4 7).length < source.length := by
  decide +kernel

end CanonicalResidual.FourLiteralCollapse.DenseFixture
