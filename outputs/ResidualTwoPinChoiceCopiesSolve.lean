import ResidualTwoPinChoiceCopiesRecovery
import ResidualAffineBoundarySyndromeGuardPathChoiceComponentsRaw

namespace CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies

open Cslib.Logic.PL Cslib.Complexity
open CanonicalResidual.PhaseJoin.GuardPathProjection.ChoiceComponents (combine combine_exact combine_known)

set_option maxRecDepth 8500
set_option maxHeartbeats 2350000

def jobs (f : Sources) : List (CNF Nat) :=
  [f.1,f.2.1,f.2.2].dedup

theorem jobs_exact (f : Sources) (g : CNF Nat) :
    g ∈ jobs f ↔ g = f.1 ∨ g = f.2.1 ∨ g = f.2.2 := by
  simp [jobs]

theorem jobs_nodup (f : Sources) : (jobs f).Nodup := List.nodup_dedup _

theorem jobs_equal_copies (f : CNF Nat) : jobs (f,f,f) = [f] := by
  simp [jobs]

def decideSource (g : CNF Nat) : Option Bool :=
  CanonicalResidual.OppositeBinaryBalance.Feedback.decide ([],g)

theorem decideSource_exact {g : CNF Nat} {b : Bool} (hit : decideSource g = some b) :
    b = true ↔ g.Satisfiable := by
  have result := CanonicalResidual.OppositeBinaryBalance.Feedback.decide_exact hit
  refine result.trans ⟨?_,?_⟩
  · rintro ⟨a,_,sat⟩
    exact ⟨a,sat⟩
  · rintro ⟨a,sat⟩
    exact ⟨a,fun _ h => (List.not_mem_nil h).elim,sat⟩

def solveSources (f : Sources) : Option Bool := combine ((jobs f).map decideSource)

private theorem jobs_sat (f : Sources) :
    (∃ g ∈ jobs f,g.Satisfiable) ↔ f.1.Satisfiable ∨ f.2.1.Satisfiable ∨ f.2.2.Satisfiable := by
  constructor
  · rintro ⟨g,used,model⟩
    rcases (jobs_exact f g).mp used with rfl | rfl | rfl
    · exact .inl model
    · exact .inr (.inl model)
    · exact .inr (.inr model)
  · rintro (left | middle | right)
    · exact ⟨f.1,(jobs_exact ..).mpr (.inl rfl),left⟩
    · exact ⟨f.2.1,(jobs_exact ..).mpr (.inr (.inl rfl)),middle⟩
    · exact ⟨f.2.2,(jobs_exact ..).mpr (.inr (.inr rfl)),right⟩

theorem solveSources_exact {f : Sources} {b : Bool} (hit : solveSources f = some b) :
    b = true ↔ f.1.Satisfiable ∨ f.2.1.Satisfiable ∨ f.2.2.Satisfiable := by
  rw [← jobs_sat f]
  constructor
  · intro yes
    obtain ⟨g,used,found⟩ := List.mem_map.mp ((combine_exact hit).mp yes)
    exact ⟨g,used,(decideSource_exact found).mp rfl⟩
  · rintro ⟨g,used,model⟩
    cases tested : decideSource g with
    | none => exact combine_known hit (List.mem_map.mpr ⟨g,used,tested⟩)
    | some b' =>
        have good := (decideSource_exact tested).mpr model
        exact (combine_exact hit).mpr (List.mem_map.mpr ⟨g,used,good ▸ tested⟩)

def solveCopies (g : CNF Nat) : Option Bool := (decompose g).bind solveSources

theorem solveCopies_exact {g : CNF Nat} {b : Bool} (hit : solveCopies g = some b) :
    b = true ↔ g.Satisfiable := by
  unfold solveCopies at hit
  cases found : decompose g with
  | none => simp [found] at hit
  | some f =>
      rw [found,Option.bind_some] at hit
      exact (solveSources_exact hit).trans (decompose_exact found).2.symm

end CanonicalResidual.ConditionalPartitionParity.Transversal.Range.TwoPin.Copies
