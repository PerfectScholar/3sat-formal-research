import ResidualColourPaletteBoundaryCompactGeometry

namespace CanonicalResidual.ColourApexFold.PaletteBoundary.CompactControls

open Cslib.Logic.PL
open Cslib.Complexity hiding Graph
open CrownSideRepair (boundary mem_boundary)
open CanonicalResidual.ProjectionWidth.ChoicePair.FrontierTables.Majority.ValueSplit
open SAT (literalVertex gadgetVertex)

set_option maxRecDepth 6000

def independentClause : CNF Nat := [[(0,true),(1,true),(2,true)]]

private abbrev p : Input := compactInput independentClause
private abbrev a (j : Nat) := gadgetVertex 0 j 0
private abbrev b (j : Nat) := gadgetVertex 0 j 1
private abbrev c (j : Nat) := gadgetVertex 0 j 2
private abbrev witness (x : Nat) := literalVertex independentClause (x,true)

def trace : List Nat := [a 1,b 1,c 1,a 2,b 2,c 2,a 3,b 3]
private def pathEdges : List Edge := trace.zip trace.tail

private theorem trace_live : trace.all (inner p).contains = true := by decide +kernel
private theorem trace_direct : pathEdges.all (fun e => adjacent (hidden p) e.1 e.2) = true := by decide +kernel

private theorem trace_edges {x y : Nat} (listed : (x,y) ∈ pathEdges) : Merge.Arc (hidden p).2 x y := by
  have edge : adjacent (hidden p) x y = true := List.all_eq_true.mp trace_direct (x,y) listed
  exact (adjacent_iff (g := hidden p)).mp edge

def ternaryPiece : List Nat := piece p (a 1)

private theorem trace_in_piece : trace ⊆ ternaryPiece := by
  have w0 : Merge.Walk (hidden p).2 (a 1) (a 1) := .refl
  have w1 := w0.tail (trace_edges (y := b 1) (by decide))
  have w2 := w1.tail (trace_edges (y := c 1) (by decide))
  have w3 := w2.tail (trace_edges (y := a 2) (by decide))
  have w4 := w3.tail (trace_edges (y := b 2) (by decide))
  have w5 := w4.tail (trace_edges (y := c 2) (by decide))
  have w6 := w5.tail (trace_edges (y := a 3) (by decide))
  have w7 := w6.tail (trace_edges (y := b 3) (by decide))
  intro x hx
  apply piece_member.mpr
  refine ⟨List.contains_iff_mem.mp (List.all_eq_true.mp trace_live x hx),?_⟩
  simp only [trace,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [w0,w1,w2,w3,w4,w5,w6,w7]

private def attachments : List Edge := [(witness 0,b 1),(witness 1,b 2),(witness 2,b 3)]

private theorem attachments_checked : attachments.all (fun e =>
    p.1.1.contains e.1 && fence p e.1 && (pinned p e.1).isNone &&
      trace.contains e.2 && adjacent p.1 e.1 e.2) = true := by decide +kernel

private theorem witnesses_in_border :
    attachments.map Prod.fst ⊆ free p (boundary p.1 ternaryPiece) := by
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  have fit := List.all_eq_true.mp attachments_checked e he
  simp only [Bool.and_eq_true,List.contains_iff_mem,and_assoc] at fit
  obtain ⟨live,fenced,unforced,inside,touches⟩ := fit
  have freeOf : pinned p e.1 = none := by simpa using unforced
  have outside : e.1 ∉ ternaryPiece := by
    intro bad
    have option := (mem_inner.mp (piece_member.mp bad).1).2
    exact Bool.false_ne_true (option.symm.trans fenced)
  exact mem_free.mpr ⟨mem_boundary.mpr ⟨live,outside,e.2,trace_in_piece inside,touches⟩,freeOf⟩

theorem piece_counts :
    ternaryPiece ∈ pieces p ∧ ternaryPiece.length = 8 ∧ (free p (boundary p.1 ternaryPiece)).length = 3 := by
  have seed : a 1 ∈ inner p := List.contains_iff_mem.mp (List.all_eq_true.mp trace_live _ List.mem_cons_self)
  have listed : ternaryPiece ∈ pieces p := component_is_piece seed
  have width : ∀ row ∈ independentClause,row.length ≤ 3 := by simp [independentClause]
  have fits := CompactGeometry.compact_capacity width listed
  obtain ⟨big,wide⟩ := Bool.and_eq_true_iff.mp fits
  have traceUnique : trace.Nodup := by decide
  have portsUnique : (attachments.map Prod.fst).Nodup := by decide
  exact ⟨listed,Nat.le_antisymm (of_decide_eq_true big) (traceUnique.length_le_of_subset trace_in_piece),
    Nat.le_antisymm (of_decide_eq_true wide) (portsUnique.length_le_of_subset witnesses_in_border)⟩

private theorem members_of_equal_lengths {xs ys : List Nat} {v : Nat}
    (distinct : xs.Nodup) (incl : xs ⊆ ys) (size : xs.length = ys.length) :
    v ∈ xs ↔ v ∈ ys := by
  refine ⟨fun h => incl h,fun live => ?_⟩
  by_contra missing
  have longer : (v :: xs).length ≤ ys.length :=
    (List.nodup_cons.mpr ⟨missing,distinct⟩).length_le_of_subset (by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact live
      · exact incl hw)
  simp only [List.length_cons,size] at longer
  omega

theorem mem_ternary_piece (x : Nat) : x ∈ ternaryPiece ↔ x ∈ trace :=
  (members_of_equal_lengths (by decide : trace.Nodup) trace_in_piece
    ((by rfl : trace.length = 8).trans piece_counts.2.1.symm)).symm

theorem mem_free_ternary_piece (x : Nat) :
    x ∈ free p (boundary p.1 ternaryPiece) ↔ x ∈ [witness 0,witness 1,witness 2] :=
  (members_of_equal_lengths (by decide : (attachments.map Prod.fst).Nodup) witnesses_in_border
    ((by rfl : (attachments.map Prod.fst).length = 3).trans piece_counts.2.2.symm)).symm

theorem binary_cap_rejects_canonical : compile 8 2 p = none := by
  have off : capacity 8 2 p ternaryPiece ≠ true := by
    intro ok
    have h : (free p (boundary p.1 ternaryPiece)).length ≤ 2 :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
    rw [piece_counts.2.2] at h
    omega
  have allBad : (pieces p).all (capacity 8 2 p) ≠ true :=
    fun h => off (List.all_eq_true.mp h _ piece_counts.1)
  simp [compile,allBad]

theorem ternary_cap_accepts_canonical : ∃ s,compile 8 3 p = some s := by
  have width : ∀ row ∈ independentClause,row.length ≤ 3 := by simp [independentClause]
  have caps : (pieces p).all (capacity 8 3 p) = true :=
    List.all_eq_true.mpr (fun _ hr => CompactGeometry.compact_capacity width hr)
  exact ⟨compiled 8 3 p,by simp [compile,triangle_test_exact.mpr (CompactGeometry.compact_triangle _),caps]⟩

end CanonicalResidual.ColourApexFold.PaletteBoundary.CompactControls
