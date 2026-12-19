import ResidualFourLiteralCollapsePaddingTable
import ResidualUniformAutarky

namespace CanonicalResidual.FourLiteralCollapse.MixedTable

open Cslib.Logic.PL
open DistinctSupports (support)

def table : CNF Nat := PaddingTable.table.map (List.map fun l =>
  (l.1,if l.1 = 4 then !l.2 else l.2))

theorem geometry : table.map (List.map Prod.fst) = PaddingTable.table.map (List.map Prod.fst) := rfl

theorem root_extends (b : Bool) : table.eval (fun v => if v = 0 then b else v != 4) = true := by
  cases b <;> decide +kernel

theorem uniform_empty (b : Bool) : UniformAutarky.greatest table b = [] := by
  cases b <;> decide +kernel

set_option maxRecDepth 4500 in
theorem distinct_pairs_wide : (List.range 9).all (fun p => (List.range 9).all (fun q =>
    (p == q) || (BoundedPivot.output (BoundedPivot.output (table,p),q)).any (fun r => decide (5 ≤ r.length)))) = true := by
  decide +kernel

theorem one_witness : (List.range 9).all (fun p =>
    let rows := BoundedPivot.output (table,p)
    rows.any (fun r => (r.length == 4) && rows.all (fun s => decide (s = r ∨ support s ≠ support r)))) = true := by
  decide +kernel

end CanonicalResidual.FourLiteralCollapse.MixedTable
