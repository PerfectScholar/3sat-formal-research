
import ConflictFanoutCap
import BicliqueAutoControls
import BicliqueSelective

namespace CanonicalResidual.Coverage.CoveragePortfolio

open Cslib.Logic.PL Cslib.Complexity SemanticSupport

/-- Prefer routes with smaller graphs before using the complete structural fallback. -/
def run (cap : Nat) (f : CNF Nat) : Option Bool :=
  (BicliqueAuto.combined cap f).orElse (fun _ =>
    (BicliqueAuto.Selective.solve cap (ChoiceLearning.prepareThree 1 f)).orElse
      (fun _ => ConflictFanout.query cap f))

theorem sound {f : CNF Nat} {cap : Nat} {b : Bool} (hit : run cap f = some b) :
    b = true ↔ f ∈ ThreeSAT := by
  cases first : BicliqueAuto.combined cap f with
  | some a =>
    have h : a = b := by simpa [run,first] using hit
    exact h ▸ BicliqueAuto.combined_sound first
  | none =>
    cases second : BicliqueAuto.Selective.solve cap (ChoiceLearning.prepareThree 1 f) with
    | some a =>
      have h : a = b := by simpa [run,first,second] using hit
      exact h ▸ BicliqueAuto.Selective.normalized_sound second
    | none =>
      exact ConflictFanout.query_sound (by simpa [run,first,second] using hit)

theorem at_fanout_row_count (f : CNF Nat) :
    ∃ b, run (ConflictFanout.input (ChoiceLearning.prepareThree 1 f)).1.1.length f = some b ∧
      (b = true ↔ f ∈ ThreeSAT) := by
  let cap := (ConflictFanout.input (ChoiceLearning.prepareThree 1 f)).1.1.length
  obtain ⟨b,last,correct⟩ := ConflictFanout.total_at_row_count f
  cases first : BicliqueAuto.combined cap f with
  | some a => exact ⟨a,by simp [run,cap,first],BicliqueAuto.combined_sound first⟩
  | none =>
    cases second : BicliqueAuto.Selective.solve cap (ChoiceLearning.prepareThree 1 f) with
    | some a => exact ⟨a,by simp [run,cap,first,second],
        BicliqueAuto.Selective.normalized_sound second⟩
    | none => exact ⟨b,by simp [run,cap,first,second,last],correct⟩

theorem k33_uses_biclique : run 3 K33.formula = some true := by
  simp [run,BicliqueAuto.k33_combined_answer]

end CanonicalResidual.Coverage.CoveragePortfolio

#print axioms CanonicalResidual.Coverage.CoveragePortfolio.at_fanout_row_count
