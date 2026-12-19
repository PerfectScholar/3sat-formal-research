import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraphProjection

/-! Recover the original directed edges by sampling the fixed padding blocks. -/
namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color key exterior edgePart forbid)
open ColourApexFold (Graph Edge)
open ColourApexFold.LargeGirthPadding (fragment wires image pad image_zero image_last pad_dimensions)
open ColourApexFold.DegreeAttachment (attach attach_dimensions)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def stride : Nat := 3*(43+23*(ColourApexFold.DegreePaddingTemplate.span 4*4))

def sampleEdge (f : CNF Nat) (i : Nat) : Edge :=
  let c := f.getD (3*i) []
  ((c.getD 0 (0,false)).1 / 3,(c.getD 1 (0,false)).1 / 3)

def sampleOriginal (f : CNF Nat) (i : Nat) : Edge :=
  ((sampleEdge f (43*i)).1,(sampleEdge f (43*i+42)).2)

def recoverEdges (f : CNF Nat) : List Edge :=
  (List.range ((OneMiddle.binaryPart f).length / stride)).map (sampleOriginal f)

private theorem block_length {α β : Type} (xs : List α) (make : α → List β) (w : Nat)
    (size : ∀ x,(make x).length = w) : (xs.flatMap make).length = w*xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,size,ih,Nat.mul_succ]
    omega

private theorem block_read {α β : Type} (xs : List α) (make : α → List β) (w : Nat)
    (size : ∀ x,(make x).length = w) {i j : Nat} (inside : i < xs.length) (slot : j < w) :
    (xs.flatMap make)[w*i+j]? = (make xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at inside
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by rw [size]; exact slot)
    | succ i =>
      have small : i < xs.length := by simpa using inside
      have lower : (make x).length ≤ w*(i+1)+j := by rw [size,Nat.mul_succ]; omega
      have shift : w*(i+1)+j-(make x).length = w*i+j := by rw [size,Nat.mul_succ]; omega
      simp only [List.flatMap_cons,List.getElem?_append_right lower,shift,List.getElem_cons_succ]
      exact ih small

private theorem reduce_fragment_length : fragment.2.length = 43 := by decide +kernel

private theorem wire_length (g : Graph) (i : Nat) : (wires g i).length = 43 := by
  exact (List.length_map ..).trans reduce_fragment_length

private theorem gate_length (e : Edge) : (edgePart e).length = 3 := by
  simp [edgePart]

private theorem sampleColour (v : Nat) : PairCompatibility.ObservedColour.key v 0 / 3 = v := by
  change (3*v+0) / 3 = v
  exact Nat.mul_div_cancel_left v (by decide)

theorem sampleEdge_exact (g : Graph) (i : Nat) (hi : i < g.2.length) :
    sampleEdge (raw g) i = g.2[i] := by
  have length : (exterior g).length = 3*g.2.length := block_length g.2 edgePart 3 gate_length
  have within : 3*i < (exterior g).length := by omega
  have row : (raw g)[3*i]? = some (forbid g.2[i] 0) := by
    rw [raw,List.getElem?_append_left within]
    have h := block_read g.2 edgePart 3 gate_length hi (j := 0) (by decide)
    exact h.trans rfl
  simp only [sampleEdge,List.getD_eq_getElem?_getD,row,Option.getD_some,forbid,
    RelativePositiveBoundary.Barrier.ReadyImage.mutexRow]
  exact Prod.ext (sampleColour _) (sampleColour _)

private theorem hard_prefix (bs : Bank) (i : Nat) (hi : i < (spaced bs).2.length) :
    sampleEdge (rawBank bs) i = (spaced bs).2[i] := by
  have kept : i < (hardGraph bs).2.length := by
    change i < ((spaced bs).2 ++ _).length
    rw [List.length_append]
    omega
  rw [rawBank,sampleEdge_exact _ i kept]
  exact List.getElem_append_left hi

private theorem block_at (bs : Bank) (i j : Nat) (hi : i < (edges bs).length) (hj : j < 43) :
    sampleEdge (rawBank bs) (43*i+j) = (wires (graph bs) i)[j]'(by rw [wire_length]; exact hj) := by
  have hm : (spaced bs).2.length = 43*(edges bs).length := (pad_dimensions (graph bs)).2
  have located : 43*i+j < (spaced bs).2.length := by omega
  have response := hard_prefix bs (43*i+j) located
  have read := block_read (List.range (edges bs).length) (wires (graph bs)) 43 (wire_length _)
    (i := i) (j := j) (by simpa) hj
  simp only [List.getElem_range] at read
  change (spaced bs).2[43*i+j]? = (wires (graph bs) i)[j]? at read
  rw [List.getElem?_eq_getElem located,List.getElem?_eq_getElem (by rw [wire_length]; exact hj)] at read
  exact response.trans (Option.some.inj read)

theorem sampleOriginal_exact (bs : Bank) (i : Nat) (hi : i < (edges bs).length) :
    sampleOriginal (rawBank bs) i = (edges bs)[i] := by
  have left := block_at bs i 0 hi (by decide)
  have right := block_at bs i 42 hi (by decide)
  have first : fragment.2[0]'(by decide) = (0,10) := by decide +kernel
  have last : fragment.2[42]'(by decide) = (1,22) := by decide +kernel
  have source : ColourApexFold.SquareParityPadding.original (graph bs) i = (edges bs)[i] := by
    exact List.getD_eq_getElem _ _ hi
  change ((sampleEdge (rawBank bs) (43*i+0)).1,(sampleEdge (rawBank bs) (43*i+42)).2) = _
  rw [left,right]
  simp only [wires,List.getElem_map,first,last,image_zero,image_last,source,Prod.eta]

theorem rawBank_binary_length (bs : Bank) :
    (OneMiddle.binaryPart (rawBank bs)).length = stride*(edges bs).length := by
  have padded := pad_dimensions (graph bs)
  have originalVertices : (graph bs).1.length = 2*(edges bs).length :=
    block_length (edges bs) (fun e => [e.1,e.2]) 2 (fun _ => rfl)
  have spaceNodes : (spaced bs).1.length = 23*(edges bs).length := by
    change (pad (graph bs)).1.length = _
    rw [padded.1,originalVertices]
    change 2*(edges bs).length+21*(edges bs).length = _
    omega
  have spaceEdges : (spaced bs).2.length = 43*(edges bs).length := padded.2
  have denseEdges := (attach_dimensions 4 (spaced bs)).2
  change (hardGraph bs).2.length = _ at denseEdges
  rw [rawBank,(raw_parts _).1,exterior,block_length _ edgePart 3 gate_length,denseEdges,spaceNodes,spaceEdges,stride]
  ring

theorem recoverEdges_exact (bs : Bank) : recoverEdges (rawBank bs) = edges bs := by
  have positive : 0 < stride := by unfold stride; omega
  rw [recoverEdges,rawBank_binary_length,Nat.mul_div_cancel_left _ positive]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa only [List.getElem_map,List.getElem_range] using sampleOriginal_exact bs i hj

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization.Recovery
