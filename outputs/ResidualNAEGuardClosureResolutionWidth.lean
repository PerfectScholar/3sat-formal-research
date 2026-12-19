import ResidualNAEGuardClosureResolutionControls
import CslibFrontier.Logics.Propositional.Resolution.Proof

namespace CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution

open Cslib.Logic.PL

set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

theorem proof_line_covered {f ls : CNF Nat} (inputWidth : ∀ r ∈ f,r.length ≤ 3)
    (h : f.IsProof ls) (limit : ∀ r ∈ ls,r.width ≤ 3) :
    ∀ r ∈ ls,Covered f r := by
  induction h with
  | nil =>
    intro r hr
    exact (List.not_mem_nil hr).elim
  | mem prior origin ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | older
    · exact covered_input origin (inputWidth _ origin)
    · exact ih (fun c hc => limit c (List.mem_cons_of_mem _ hc)) r older
  | @resolvent ls c d v prior left right pos neg ih =>
    have old := ih (fun r hr => limit r (List.mem_cons_of_mem _ hr))
    intro r hr
    rcases List.mem_cons.mp hr with rfl | older
    · let result := c.resolvent d v
      let target := result.dedup
      have small : target.length ≤ 3 := by
        have count : target.length = result.width := by
          rw [Clause.width,← List.toFinset_card_of_nodup (List.nodup_dedup result)]
          simp
        rw [count]
        exact limit result List.mem_cons_self
      have sub : BoundedInputResolution.join c d (v,true) ⊆ target := by
        intro l hl
        simp only [BoundedInputResolution.join,BoundedInputResolution.without,List.mem_append,
          List.mem_filter,bne_iff_ne,BoundedInputResolution.opposite] at hl
        apply List.mem_dedup.mpr
        exact Clause.mem_resolvent.mpr hl
      exact covered_mono (covered_resolve (old c left) (old d right) sub small)
        (List.dedup_sublist result).subset
    · exact old r older

theorem ordinary_width_three_refutation_in_closure {f : CNF Nat}
    (width : ∀ r ∈ f,r.length ≤ 3) (refutes : f.RefutableInWidth 3) :
    [] ∈ ThreeLiteralClosure.closure f := by
  obtain ⟨lines,proof,empty,bound⟩ := refutes
  exact (covered_empty_iff f).mp (proof_line_covered width proof bound [] empty)

namespace Controls

open CanonicalResidual.NAE (fano)

private inductive Line
  | input (index : Nat)
  | resolve (var positive negative : Nat)

private def play (f history : CNF Nat) : Line → Option (CNF Nat)
  | .input index => (f[index]?).map (· :: history)
  | .resolve var positive negative => do
      let left ← history[positive]?
      let right ← history[negative]?
      if (var,true) ∈ left ∧ (var,false) ∈ right then
        some (left.resolvent right var :: history)
      else none

private theorem play_sound {f history out : CNF Nat} (proof : f.IsProof history)
    {line : Line} (good : play f history line = some out) : f.IsProof out := by
  cases line with
  | input i =>
    cases h : f[i]? with
    | none => simp [play,h] at good
    | some row =>
      obtain rfl : row :: history = out := by simpa [play,h] using good
      exact proof.mem (List.mem_of_getElem? h)
  | resolve v i j =>
    cases h₁ : history[i]? with
    | none => simp [play,h₁] at good
    | some c =>
      cases h₂ : history[j]? with
      | none => simp [play,h₁,h₂] at good
      | some d =>
        by_cases signs : (v,true) ∈ c ∧ (v,false) ∈ d
        · obtain rfl : c.resolvent d v :: history = out := by simpa [play,h₁,h₂,signs] using good
          exact proof.resolvent v (List.mem_of_getElem? h₁) (List.mem_of_getElem? h₂) signs.1 signs.2
        · simp [play,h₁,h₂,signs] at good

/- The bounded search supplied line indices. Replay checks both parents and the pivot. -/
private def script : List Line :=
  [.input 0, .input 1, .input 2, .input 3, .input 4,
   .input 5, .input 6, .input 7, .input 8, .input 9,
   .input 10, .input 11, .input 12, .input 13, .resolve 1 11 12,
   .resolve 1 14 11, .resolve 1 11 14, .resolve 1 12 13, .resolve 1 17 12, .resolve 1 16 13,
   .resolve 2 11 12, .resolve 2 14 11, .resolve 2 15 7, .resolve 2 14 8, .resolve 2 8 16,
   .resolve 2 9 15, .resolve 2 19 9, .resolve 6 10 19, .resolve 7 10 16, .resolve 5 16 11,
   .resolve 6 23 11, .resolve 2 12 23, .resolve 7 21 12, .resolve 6 11 19, .resolve 6 11 14,
   .resolve 5 11 21, .resolve 5 15 11, .resolve 5 24 11, .resolve 2 29 10, .resolve 6 10 25,
   .resolve 2 9 30, .resolve 6 28 8, .resolve 5 7 8, .resolve 6 16 7, .resolve 7 7 12,
   .resolve 7 15 7, .resolve 7 7 34, .resolve 7 36 6, .resolve 7 4 5, .resolve 6 3 4,
   .resolve 5 3 10, .resolve 5 9 3, .resolve 3 2 1, .resolve 3 1 4, .resolve 4 0 1]

private def runProof := script.foldlM (play fano) []

private theorem fold_sound {f : CNF Nat} (ls : List Line) {start finish : CNF Nat}
    (proof : f.IsProof start) (replay : ls.foldlM (play f) start = some finish) :
    f.IsProof finish := by
  induction ls generalizing start with
  | nil =>
    obtain rfl : start = finish := by simpa using replay
    exact proof
  | cons l tail ih =>
    rw [List.foldlM_cons] at replay
    cases h : play f start l with
    | none => simp [h] at replay
    | some next => exact ih (play_sound proof h) (by simpa [h] using replay)

theorem fano_width_four : fano.RefutableInWidth 4 := by
  have checked :
      (match runProof with
      | none => false
      | some lines => lines.contains [] && lines.all (fun c => decide (c.width ≤ 4))) = true := by
    decide +kernel
  cases replay : runProof with
  | none => simp [replay] at checked
  | some lines =>
    have verified : lines.contains [] = true ∧ lines.all (fun c => decide (c.width ≤ 4)) = true := by
      simpa [replay,Bool.and_eq_true_iff] using checked
    exact ⟨lines,fold_sound script .nil replay,List.contains_iff_mem.mp verified.1,
      fun c hc => of_decide_eq_true (List.all_eq_true.mp verified.2 c hc)⟩

theorem fano_not_width_three : ¬ fano.RefutableInWidth 3 := by
  intro h
  exact fano_no_width_three_refutation (ordinary_width_three_refutation_in_closure fano_width h)

end Controls
end CanonicalResidual.LiteralSelector.NAEGuardQuotient.Closure.Resolution
