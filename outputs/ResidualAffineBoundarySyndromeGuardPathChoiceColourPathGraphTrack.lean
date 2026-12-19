import ResidualAffineBoundarySyndromeGuardPathChoiceColourPathGraph

namespace CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization

open Cslib.Logic.PL
open CanonicalResidual.WideRelativeCompletion
open PairCompatibility.ObservedColour (Color)
open ColourApexFold (Edge)
open Cofactor (Assignment)

set_option maxHeartbeats 1250000
set_option maxRecDepth 4450

def shade (b : Bool) : Color := if b then 1 else 2

def Anchored (a : Nat → Color) : Prop := ∀ c : Color,a (pole c.val) = c

def PathFit (a : Assignment) (t : Track) (c : Nat → Color) : Prop :=
  c 0 = 0 ∧ c ((signals t).length+1) = 0 ∧
    (∀ i (hi : i < (signals t).length),c (i+1) ≠ shade (read a ((signals t)[i]'hi))) ∧
    ∀ i,i < (signals t).length+1 → c i ≠ c (i+1)

theorem shades_distinct {u v : Bool} : shade u ≠ shade v ↔ u ≠ v := by
  cases u <;> cases v <;> decide

theorem shade_nonzero (u : Bool) : shade u ≠ 0 := by cases u <;> decide

theorem is_anchor {c : Color} (h₁ : c ≠ 1) (h₂ : c ≠ 2) : c = 0 := by
  fin_cases c <;> simp_all

private theorem anchor_exact (c : Color) : has anchor c = true ↔ c = 0 := by
  fin_cases c <;> decide

private theorem palette_exact (b : Bool) (c : Color) :
    has (palette b) c = true ↔ c ≠ shade b := by
  cases b <;> fin_cases c <;> decide

theorem masks_shape (a : Assignment) (t : Track) :
    masks a t = anchor :: ((signals t).map (fun s => palette (read a s)) ++ [anchor]) := by
  have same : t.flatMap (fun p => [palette (read a p.1),palette (read a p.2)]) =
      (signals t).map (fun s => palette (read a s)) := by
    induction t with
    | nil => rfl
    | cons p tail ih => simp [signals] at ih ⊢; exact ih
  simp only [masks,same]

theorem masks_length (a : Assignment) (t : Track) :
    (masks a t).length = (signals t).length+2 := by simp [masks_shape]

private theorem masks_start (a : Assignment) (t : Track) :
    (masks a t)[0]'(by rw [masks_length]; omega) = anchor := rfl

private theorem masks_end (a : Assignment) (t : Track) :
    (masks a t)[(signals t).length+1]'(by rw [masks_length]; omega) = anchor := by
  simp only [masks_shape,List.getElem_cons_succ]
  have h : ((signals t).map (fun s => palette (read a s))).length ≤ (signals t).length := by simp
  rw [List.getElem_append_right h]
  simp

private theorem masks_inside (a : Assignment) (t : Track) (i : Nat) (hi : i < (signals t).length) :
    (masks a t)[i+1]'(by rw [masks_length]; omega) = palette (read a (signals t)[i]) := by
  simp only [masks_shape,List.getElem_cons_succ]
  have inside : i < ((signals t).map (fun s => palette (read a s))).length := by simpa
  rw [List.getElem_append_left inside,List.getElem_map]

theorem fits_exact (a : Assignment) (t : Track) (c : Nat → Color) :
    Fits (masks a t) c ↔ PathFit a t c := by
  constructor
  · rintro ⟨paletteFit,step⟩
    refine ⟨(anchor_exact _).mp ?_,(anchor_exact _).mp ?_,
      fun i hi => (palette_exact _ _).mp ?_,fun i hi => step i (by rw [masks_length]; omega)⟩
    · simpa only [masks_start] using paletteFit 0 (by rw [masks_length]; omega)
    · simpa only [masks_end] using paletteFit ((signals t).length+1) (by rw [masks_length]; omega)
    · simpa only [masks_inside a t i hi] using paletteFit (i+1) (by rw [masks_length]; omega)
  · rintro ⟨first,last,interior,step⟩
    refine ⟨?_,fun i hi => step i (by rw [masks_length] at hi; omega)⟩
    intro i hi
    cases i with
    | zero => simpa only [masks_start] using (anchor_exact _).mpr first
    | succ i =>
      by_cases endIndex : i = (signals t).length
      · subst i
        simpa only [masks_end] using (anchor_exact _).mpr last
      · have inside : i < (signals t).length := by rw [masks_length] at hi; omega
        simpa only [masks_inside a t i inside] using (palette_exact _ _).mpr (interior i inside)

theorem track_colouring (a : Assignment) (t : Track) :
    keeps a t = true ↔ ∃ c : Nat → Color,PathFit a t c :=
  (accepts_exact (masks a t)).trans (exists_congr (fits_exact a t))

theorem track_edges_exact (a : Assignment) (paint : Nat → Color) (t : Track) (r : Nat)
    (fixed : Anchored paint) (ports : ∀ s ∈ signals t,paint (port s) = shade (read a s)) :
    (∀ e ∈ trackEdges r t,paint e.1 ≠ paint e.2) ↔ PathFit a t (fun i => paint (node r i)) := by
  have one : paint (pole 1) = 1 := fixed 1
  have two : paint (pole 2) = 2 := fixed 2
  constructor
  · intro proper
    have endFit (e : Edge) (ends : e ∈ terminals r (signals t)) : paint e.1 ≠ paint e.2 :=
      proper e (List.mem_append_right _ ends)
    refine ⟨is_anchor ?_ ?_,is_anchor ?_ ?_,?_,?_⟩
    · rw [← one]
      exact endFit (node r 0,pole 1) (by simp [terminals])
    · rw [← two]
      exact endFit (node r 0,pole 2) (by simp [terminals])
    · rw [← one]
      exact endFit (node r ((signals t).length+1),pole 1) (by simp [terminals])
    · rw [← two]
      exact endFit (node r ((signals t).length+1),pole 2) (by simp [terminals])
    · intro i hi
      let s := (signals t)[i]
      have item : (s,i) ∈ (signals t).zipIdx :=
        List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_some_iff.mpr ⟨hi,rfl⟩)
      rw [← ports s (List.getElem_mem hi)]
      exact proper (node r (i+1),port s) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem item)))
    · intro i hi
      exact proper (node r i,node r (i+1)) (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_range.mpr hi))))
  · rintro ⟨first,last,interior,step⟩ e he
    change e ∈ line r (signals t) ++ spokes r (signals t) ++ terminals r (signals t) at he
    rcases List.mem_append.mp he with old | ends
    · rcases List.mem_append.mp old with main | link
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp main
        exact step i (List.mem_range.mp hi)
      · obtain ⟨⟨s,i⟩,hit,rfl⟩ := List.mem_map.mp link
        have looked : (signals t)[i]? = some s := List.mem_zipIdx_iff_getElem?.mp hit
        obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp looked
        change paint (node r (i+1)) ≠ paint (port (signals t)[i])
        rw [ports _ (List.getElem_mem hi)]
        exact interior i hi
    · simp only [terminals,List.mem_cons,List.not_mem_nil,or_false] at ends
      change paint (node r 0) = 0 at first
      change paint (node r ((signals t).length+1)) = 0 at last
      rcases ends with rfl | rfl | rfl | rfl <;>
        simp only [first,last,one,two] <;> decide

end CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceColourFrame.Interface.Path.Symbolic.Realization
