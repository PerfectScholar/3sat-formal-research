import ModThreeMixedDemandSharedSignNative
import ResidualConflictRectangleLower

namespace CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign.Replay

open Cslib.Logic.PL
open ConflictTransversal (Vertex actual)
open ConflictTransversal.Rectangle (single pair rectangle_clause_lower)
open DemandFixedImage (label label_injective)

set_option maxHeartbeats 3100000
set_option maxRecDepth 17000

private def positive : Clause Nat := [(0,true),(1,true),(2,true)]
private def negative : Clause Nat := [(0,false),(1,true),(2,true)]

def source (p q : Nat) : CNF Nat := List.replicate p positive ++ List.replicate q negative

private def left {p : Nat} (i : Fin p) : Vertex := (i.val,0)
private def right (p : Nat) {q : Nat} (j : Fin q) : Vertex := (p+j.val,0)

private theorem left_reads {p q : Nat} (i : Fin p) :
    actual (source p q) (left i) = some (0,true) := by
  have before : i.val < (List.replicate p positive).length := by simp
  change ((List.replicate p positive ++ List.replicate q negative)[i.val]?.bind fun r => r[0]?) = _
  rw [List.getElem?_append_left before,List.getElem?_replicate_of_lt i.isLt]
  rfl

private theorem right_reads {p q : Nat} (j : Fin q) :
    actual (source p q) (right p j) = some (0,false) := by
  have after : (List.replicate p positive).length ≤ p+j.val := by simp
  change ((List.replicate p positive ++ List.replicate q negative)[p+j.val]?.bind fun r => r[0]?) = _
  rw [List.getElem?_append_right after,List.length_replicate,Nat.add_sub_cancel_left,List.getElem?_replicate_of_lt j.isLt]
  rfl

private theorem cross {p q : Nat} (i : Fin p) (j : Fin q) :
    (left i,right p j) ∈ DemandFixedImage.edges (source p q) :=
  List.mem_append_left _ (ConflictTransversal.edge_iff.mpr
    ⟨(0,true),(0,false),left_reads i,right_reads j,rfl,rfl,rfl⟩)

private theorem frame_single (f : CNF Nat) (i : Nat) :
    (DemandFixedImage.frame f).eval (single i) = true := by
  apply (explicit_frame_edges _ _).mpr
  rintro ⟨u,v⟩ edge on
  apply Bool.eq_false_iff.mpr
  intro together
  have before : label u = i := beq_iff_eq.mp on
  have after : label v = i := beq_iff_eq.mp together
  have same := label_injective (before.trans after.symm)
  subst v
  exact DemandFixedImage.loopless f u edge

theorem rectangle_quadratic (p q : Nat) (g : CNF Nat)
    (same : ∀ a : Nat → Bool,g.eval a = (DemandFixedImage.frame (source p q)).eval a) : p*q ≤ g.length := by
  apply rectangle_clause_lower (left := label ∘ (left (p := p))) (right := label ∘ (right p (q := q)))
  · intro i j equal
    exact Fin.ext (congrArg Prod.fst (label_injective equal))
  · intro i j equal
    apply Fin.ext
    have coincide := congrArg Prod.fst (label_injective equal)
    change p+i.val = p+j.val at coincide
    omega
  · intro i j equal
    have overlap := congrArg Prod.fst (label_injective equal)
    change i.val = p+j.val at overlap
    omega
  · intro i
    rw [same]
    exact frame_single _ _
  · intro j
    rw [same]
    exact frame_single _ _
  · intro i j
    rw [same]
    apply Bool.eq_false_iff.mpr
    intro yes
    have refuses := (explicit_frame_edges _ _).mp yes _ (cross i j)
    simp [pair,single] at refuses

theorem rectangle_shared_linear (p q : Nat) : (frame (source p q)).length ≤ 12*(p+q) := by
  have small : ∀ c ∈ source p q,c.length ≤ 3 := by
    intro c used
    rcases List.mem_append.mp used with before | after
    · rw [(List.mem_replicate.mp before).2]
      decide
    · rw [(List.mem_replicate.mp after).2]
      decide
  simpa [source] using frame_count_le small

end CanonicalResidual.ModThreeDense.MixedMasks.Relative.DemandSharedSign.Replay
