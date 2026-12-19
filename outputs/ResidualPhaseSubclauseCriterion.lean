import ResidualPhaseSubclauseRun

namespace CanonicalResidual.PhaseSubclause

open Cslib.Logic.PL
open WidthThreeProjection (short)
open BinarySubclause (Entails)

theorem old_row_shape {p : BoundedPivot.Input} (wide : ∀ r ∈ p.1, r.length ≤ 3)
    {r : Clause Nat} (hr : r ∈ WidthThreeProjection.candidate p) : r.Nodup ∧ r.length ≤ 4 := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp (List.mem_filter.mp hr).1)
  have old : s ∈ BoundedPivot.output p := WidthThreeProjection.raw_subset p (List.mem_filter.mp hs).1
  refine ⟨List.nodup_dedup _,(List.dedup_sublist _).length_le.trans ?_⟩
  rcases List.mem_append.mp old with kept | projected
  · exact (wide s (List.mem_filter.mp kept).1).trans (by decide)
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp projected
    obtain ⟨a,ha,next⟩ := List.mem_flatMap.mp hq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp next
    have bound (bit : Bool) (c : Clause Nat) (hc : c ∈ BoundedPivot.phase p bit) : c.length ≤ 2 := by
      have member : ContextualBinaryPivot.withFrame p bit ∈ ContextualBinaryPivot.phases p := by
        cases bit <;> simp [ContextualBinaryPivot.phases]
      exact ContextualBinaryPivot.phases_binary wide _ member c (List.mem_append_right _ hc)
    have size := Nat.add_le_add (bound false a ha) (bound true b hb)
    simpa only [List.length_append] using ((List.dedup_sublist (a ++ b)).length_le.trans
      (show (a ++ b).length ≤ 4 from by simpa only [List.length_append] using size))

theorem accepts_iff_common_subclauses {p : BoundedPivot.Input} (wide : ∀ r ∈ p.1, r.length ≤ 3) :
    accepts p = true ↔ ∀ r ∈ WidthThreeProjection.candidate p, 3 < r.length →
      ∃ q : Clause Nat, q.length ≤ 3 ∧ q ⊆ r ∧ Entails (ContextualBinaryPivot.withFrame p false) q ∧
        Entails (ContextualBinaryPivot.withFrame p true) q := by
  let g := WidthThreeProjection.candidate p
  have width : p.1.all short = true := List.all_eq_true.mpr (fun r hr => decide_eq_true (wide r hr))
  rw [accepts,candidate,ite_eq_left width,patch]
  by_cases old : g.all short = true
  · rw [ite_eq_left old]
    refine ⟨fun _ r hr long => ?_,fun _ => old⟩
    exact (Nat.not_le_of_lt long (of_decide_eq_true (List.all_eq_true.mp old r hr))).elim
  · rw [ite_eq_right old]
    simp only [List.all_eq_true,List.mem_dedup,List.forall_mem_map,short,decide_eq_true_eq]
    have exactOn (r : Clause Nat) (hr : r ∈ g) (long : 3 < r.length) := by
      have shape := old_row_shape wide hr
      have four : r.length = 4 := by omega
      have large : short r = false := by simp [short,Nat.not_le_of_lt long]
      have scope : r ⊆ alphabet g := fun l hl =>
        List.mem_dedup.mpr (List.mem_flatten.mpr ⟨r,List.mem_filter.mpr ⟨hr,by simp [large]⟩,hl⟩)
      exact shorten_complete wide scope shape.1 four
    constructor
    · intro all r hr long
      exact (exactOn r hr long).mp (all r hr)
    · intro all r hr
      by_cases long : 3 < r.length
      · exact (exactOn r hr long).mpr (all r hr long)
      · have small : r.length ≤ 3 := Nat.le_of_not_gt long
        simp [shorten,short,small]

end CanonicalResidual.PhaseSubclause

#print axioms CanonicalResidual.PhaseSubclause.accepts_iff_common_subclauses
