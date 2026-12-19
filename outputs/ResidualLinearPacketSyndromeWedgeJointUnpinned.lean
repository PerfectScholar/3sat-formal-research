import ResidualLinearPacketSyndromeWedgeJointClosure
import ResidualLinearPacketSyndromeWedgeAffineBoundary

namespace CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint

open Cslib.Logic.PL Cslib.Complexity

set_option maxHeartbeats 1650000
set_option maxRecDepth 11000

private theorem signature_unpinned {ws : List Wedge} {w : Wedge} (used : w ∈ ws) :
    signature (Contraction.table (names ([],ws)) []) w =
      ((w.1,false),(w.2.1,false),(w.2.2,false)) := by
  have inside {v : Nat} (hv : v ∈ wedgeNames w) : v ∈ names ([],ws) :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨w,used,hv⟩)
  have a := no_pins_lookup (inside (v := w.1) (by simp [wedgeNames]))
  have b := no_pins_lookup (inside (v := w.2.1) (by simp [wedgeNames]))
  have c := no_pins_lookup (inside (v := w.2.2) (by simp [wedgeNames]))
  simp only [signature,a,b,c]

private theorem zero_offset_order (a b c : Nat) :
    (ordered ((a,false),(b,false),(c,false))).1.2 = false ∧
      (ordered ((a,false),(b,false),(c,false))).2.1.2 = false ∧
      (ordered ((a,false),(b,false),(c,false))).2.2.2 = false := by
  have reorder12 (r : Row) (h : r.1.2 = false ∧ r.2.1.2 = false ∧ r.2.2.2 = false) :
      (order12 r).1.2 = false ∧ (order12 r).2.1.2 = false ∧ (order12 r).2.2.2 = false := by
    unfold order12
    split
    · exact h
    · exact ⟨h.2.1,h.1,h.2.2⟩
  have reorder23 (r : Row) (h : r.1.2 = false ∧ r.2.1.2 = false ∧ r.2.2.2 = false) :
      (order23 r).1.2 = false ∧ (order23 r).2.1.2 = false ∧ (order23 r).2.2.2 = false := by
    unfold order23
    split
    · exact h
    · exact ⟨h.1,h.2.2,h.2.1⟩
  exact reorder12 _ (reorder23 _ (reorder12 _ ⟨rfl,rfl,rfl⟩))

theorem select_unpinned (ws : List Wedge) : select ([],ws) = none := by
  have phase (t : Tag) (used : t ∈ tags ([],ws)) : t.2 = (false,false) := by
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_dedup.mp used)
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    change (normalize (signature (Contraction.table (names ([],ws)) []) w)).2 = _
    rw [signature_unpinned hw]
    obtain ⟨a,b,c⟩ := zero_offset_order w.1 w.2.1 w.2.2
    simp only [normalize,a,b,c,Bool.false_xor]
  simp only [select,List.findSome?_eq_none_iff]
  intro a ha b hb
  simp [fuse,phase a ha,phase b hb]

private theorem iterate_eq_of_step {α : Type} {f : α → α} {x : α} (fixed : f x = x) (n : Nat) :
    (f^[n]) x = x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,fixed]

theorem close_unpinned {ws : List Wedge}
    (distinct : ∀ w ∈ ws, w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2) :
    close ([],ws) = ([],ws) := by
  have unary : Feedback.step ([],ws) = ([],ws) := (Feedback.step_fixed_iff _).mpr (by
    intro w hw
    obtain ⟨xy,xz,yz⟩ := distinct w hw
    rw [signature_unpinned hw]
    simp [collapse,xy,xz,yz])
  have first : Feedback.close ([],ws) = ([],ws) := iterate_eq_of_step unary _
  have joint : advance ([],ws) = ([],ws) := by simp [advance,select_unpinned]
  unfold close
  rw [first,iterate_eq_of_step joint]

attribute [local irreducible] menusFor in
theorem solveCNF_unpinned_open (f : CNF Nat) (nonempty : menusFor f ≠ []) :
    solveCNF (f,[]) = none := by
  let ws := (menusFor f).map fromMenu
  have edgeDistinct : ∀ w ∈ ws, w.1 ≠ w.2.1 ∧ w.1 ≠ w.2.2 ∧ w.2.1 ≠ w.2.2 := by
    intro w hw
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨a,b,c,ab,bc,rfl⟩ := menusFor_positive_wedges f m hm
    exact ⟨Nat.ne_of_lt ab,Nat.ne_of_lt (ab.trans bc),Nat.ne_of_lt bc⟩
  have someRow : ws ≠ [] := by simpa [ws] using nonempty
  unfold solveCNF Feedback.fromCNF solve
  change WedgeContraction.attempt (close ([],ws)) = none
  rw [close_unpinned edgeDistinct]
  exact distinct_unpinned_open someRow edgeDistinct

end CanonicalResidual.ParityElimination.WidthTwo.SupportForest.Cycles.Representatives.Syndrome.CutKernel.PartialCut.WedgeContraction.PairFusion.Joint
