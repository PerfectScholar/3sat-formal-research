import ResidualFourLiteralCollapseDense

/-! Finite witnesses for the padded family of paired-pivot obstructions. -/
namespace CanonicalResidual.FourLiteralCollapse.PaddingTable

open Cslib.Logic.PL
open DistinctSupports (support)

def table : CNF Nat :=
  [[(0,false),(1,true),(2,false)],[(3,false),(4,true),(5,true)],[(6,false),(7,true),(8,false)],
   [(0,true),(3,false),(6,true)],[(1,false),(4,true),(7,false)],[(2,true),(5,false),(8,true)],
   [(0,true),(4,false),(8,true)],[(1,false),(5,false),(6,true)],[(2,true),(3,true),(7,true)],
   [(0,false),(5,true),(7,false)],[(1,false),(3,true),(8,true)],[(2,true),(4,true),(6,false)]]

theorem geometry :
    table.map (List.map Prod.fst) = DenseLinearPadding.table.map (List.map Prod.fst) := rfl

theorem root_extends (b : Bool) : table.eval (fun v => if v = 0 then b else true) = true := by
  cases b <;> decide +kernel

theorem both_signs : (List.range 9).all (fun v =>
    table.any (fun r => r.contains (v,false)) && table.any (fun r => r.contains (v,true))) = true := by
  decide +kernel

set_option maxRecDepth 4500 in
theorem all_distinct_pairs_have_wide_row : (List.range 9).all (fun p => (List.range 9).all (fun q =>
    (p == q) || (BoundedPivot.output (BoundedPivot.output (table,p),q)).any (fun r => decide (5 ≤ r.length)))) = true := by
  decide +kernel

private theorem one_witness_check : (List.range 9).all (fun p =>
    let rows := BoundedPivot.output (table,p)
    rows.any (fun r => (r.length == 4) && rows.all (fun s =>
      decide (s = r ∨ support s ≠ support r)))) = true := by
  decide +kernel

theorem one_witness {p : Nat} (bound : p < 9) :
    ∃ r ∈ BoundedPivot.output (table,p), r.length = 4 ∧
      ∀ s ∈ BoundedPivot.output (table,p),support s = support r → s = r := by
  have found := List.all_eq_true.mp one_witness_check p (List.mem_range.mpr bound)
  obtain ⟨r,used,yes⟩ := List.any_eq_true.mp found
  refine ⟨r,used,beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1,?_⟩
  intro s seen same
  exact (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 s seen)).resolve_right
    (fun other => other same)

theorem twice_wide {p q : Nat} (hp : p < 9) (hq : q < 9) (different : p ≠ q) :
    ∃ r ∈ BoundedPivot.output (BoundedPivot.output (table,p),q), 5 ≤ r.length := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp all_distinct_pairs_have_wide_row p
    (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simpa [different] using found

theorem table_linear : HornPair.LinearThree table := by
  unfold HornPair.LinearThree
  decide +kernel

theorem range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (used : l ∈ r) : l.1 < 9 := by
  have every : table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp every r hr) l used)

end CanonicalResidual.FourLiteralCollapse.PaddingTable
