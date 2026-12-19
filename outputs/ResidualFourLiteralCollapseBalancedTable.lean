import ResidualFourLiteralCollapsePaddingTable
import ResidualAutarkyProfile

/-! Local certificates for balanced signed incidences and paired-pivot width witnesses. -/
namespace CanonicalResidual.FourLiteralCollapse.BalancedTable

open Cslib.Logic.PL AutarkyWidth
open DistinctSupports (support)

def table : CNF Nat :=
  [[(0,false),(1,true),(2,false)],[(3,false),(4,false),(5,true)],[(6,true),(7,false),(8,true)],
   [(0,true),(3,true),(6,false)],[(1,false),(4,false),(7,false)],[(2,false),(5,false),(8,false)],
   [(0,true),(4,true),(8,false)],[(1,false),(5,true),(6,false)],[(2,true),(3,false),(7,true)],
   [(0,false),(5,false),(7,true)],[(1,true),(3,true),(8,true)],[(2,true),(4,true),(6,true)]]

theorem geometry : table.map (List.map Prod.fst) = PaddingTable.table.map (List.map Prod.fst) := rfl

theorem root_extends (b : Bool) : table.eval (fun v =>
    if v = 0 then b else (v != 1) && (v != 2)) = true := by
  cases b <;> decide +kernel

theorem balanced : (List.range 9).all (fun v =>
    (AutarkyProfile.occurrences table (v,false) == 2) &&
    (AutarkyProfile.occurrences table (v,true) == 2)) = true := by
  decide +kernel

theorem uniform_empty (b : Bool) : UniformAutarky.greatest table b = [] := by
  cases b <;> decide +kernel

def profile (root : Bool) (override : Option Nat) (v : Nat) : Bool :=
  if v = 0 then root else override == some v

theorem profiles_empty (root : Bool) :
    (none :: (List.range 9).map some).all (fun o =>
      decide (greatestAutarky table (profile root o) = ∅)) = true := by
  cases root <;> decide +kernel

theorem only_empty {root : Bool} {o : Option Nat} {names : Finset Nat}
    (admitted : o ∈ none :: (List.range 9).map some)
    (inside : names ⊆ table.vars.toFinset) (safe : Autarky table names (profile root o)) : names = ∅ := by
  have empty : greatestAutarky table (profile root o) = ∅ :=
    of_decide_eq_true (List.all_eq_true.mp (profiles_empty root) o admitted)
  have sub := AutarkyWidth.greatest_contains safe inside
  rw [empty] at sub
  exact Finset.eq_empty_iff_forall_notMem.mpr (fun v used => Finset.notMem_empty v (sub used))

set_option maxRecDepth 4500 in
theorem distinct_pairs_wide : (List.range 9).all (fun p => (List.range 9).all (fun q =>
    (p == q) || (BoundedPivot.output (BoundedPivot.output (table,p),q)).any
      (fun r => decide (5 ≤ r.length)))) = true := by
  decide +kernel

private theorem one_witness_check : (List.range 9).all (fun p =>
    let rows := BoundedPivot.output (table,p)
    rows.any (fun r => (r.length == 4) && rows.all (fun s => decide (s = r ∨ support s ≠ support r)))) = true := by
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
  have found := List.all_eq_true.mp (List.all_eq_true.mp distinct_pairs_wide p
    (List.mem_range.mpr hp)) q (List.mem_range.mpr hq)
  simpa [different] using found

theorem table_linear : HornPair.LinearThree table := by
  unfold HornPair.LinearThree
  decide +kernel

theorem range {r : Clause Nat} (hr : r ∈ table) {l : Literal Nat} (used : l ∈ r) : l.1 < 9 := by
  have every : table.all (fun r => r.all (fun l => decide (l.1 < 9))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp every r hr) l used)

theorem private_count {v : Nat} (hv : v < 9) (bit : Bool) : AutarkyProfile.occurrences table (v,bit) = 2 := by
  have got := Bool.and_eq_true_iff.mp (List.all_eq_true.mp balanced v (List.mem_range.mpr hv))
  cases bit
  · exact beq_iff_eq.mp got.1
  · exact beq_iff_eq.mp got.2

end CanonicalResidual.FourLiteralCollapse.BalancedTable
