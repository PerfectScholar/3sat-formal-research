import ResidualParallelProjection
import ResidualTwoTerminalNAEBarrier

/-! The high-expansion obstruction persists for arbitrary proposed parallel layouts. -/
namespace CanonicalResidual.NAE

open Cslib.Logic.PL

theorem parallel_declines (edges : Hypergraph) (k : Nat) (size : ThreeUniform edges)
    (expand : LargeUnions edges (k+2)) (bad : ¬ ∃ a, Coloring edges a)
    (minimal : ∀ e ∈ edges, ∃ a, Coloring (edges.erase e) a)
    (regions : List TwoTerminal.Region) : ParallelProjection.tryBinary k (encode edges,regions) = none := by
  let p : ParallelProjection.Presentation := (encode edges,regions)
  change ParallelProjection.tryBinary k p = none
  by_cases good : ParallelProjection.layoutOK k p = true
  · have live : edges.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro empty
      exact bad ⟨fun _ => false,by simp [empty,Coloring]⟩
    have noLeaf e he v hv := no_leaf_of_minimal_noncolorable edges size bad minimal (e := e) he (v := v) hv
    have empty : regions = [] := by
      by_contra nonempty
      obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil regions nonempty
      have allowed := ((ParallelProjection.layoutOK_iff k p).mp good).allowed q hq
      exact (no_small_two_terminal_region edges k size expand noLeaf q.1 q.2) allowed
    obtain ⟨e,he⟩ := live
    have present : row e true ∈ encode edges := mem_encode.mpr ⟨e,he,true,rfl⟩
    have outside : row e true ∈ TwoTerminal.outsideRows p.1 (ParallelProjection.interiors p.2) := by
      apply TwoTerminal.mem_outside.mpr
      refine ⟨present,?_⟩
      intro l _
      simp [p,empty,ParallelProjection.interiors]
    have rowSize : (row e true).length = 3 := by
      simpa [row] using size e he
    have wide : ((TwoTerminal.outsideRows p.1 (ParallelProjection.interiors p.2)).all
        fun r => decide (r.length ≤ 2)) = false := by
      apply Bool.eq_false_iff.mpr
      intro fits
      have narrow : (row e true).length ≤ 2 := of_decide_eq_true (List.all_eq_true.mp fits _ outside)
      omega
    simp [ParallelProjection.tryBinary,good,wide]
  · have declined := Bool.eq_false_iff.mpr good
    simp [ParallelProjection.tryBinary,declined]

end CanonicalResidual.NAE

#print axioms CanonicalResidual.NAE.parallel_declines
